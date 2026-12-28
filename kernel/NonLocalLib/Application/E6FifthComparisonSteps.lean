module

public import NonLocalLib.Application.E5ParabolicConversions
public import NonLocalLib.Application.E6FifthRadialEstimates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Comparison at an implicit Euler step

Test the two oriented equations at a compactly supported defect.
Separate the favorable integral from the adverse exterior tail.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Fifth
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow
open E6EulerSpatial E6EulerWeakStep
open E6Continue.Linear E6StepMoment
open E5Parabolic E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
variable [FractionalOrder E]
local notation "sF" => orderAt E
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E (orderAt E)
local notation "bond" => jumps μ (orderAt E) c
variable {G P T : Energy (jumps μ (orderAt E) c)} {D₁ W₀ W₁ : E → ℝ}

/-! ## Oriented implicit equations and testing with a smooth window -/

section
def March (μ : Measure E) (c h : ℝ) (W₀ W₁ D₁ : E → ℝ) : Prop :=
  ∃ G : Energy (jumps μ (orderAt E) c), Lift (jumps μ (orderAt E) c) D₁ G ∧
    ∀ φ P, Test (jumps μ (orderAt E) c) φ P → Integrable φ μ →
      E5Tests.dual μ (W₁ - W₀) φ = -h * ⟪G,P⟫

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem march_law (hm : 0 < m) (hs : E6Jump.Step μ bond m h u v G)
    (hv : Integrable v μ) (e j a : ℝ) :
    March μ c h (gap a j v) (gap a j u) (gap e j (pressure m ∘ u)) := by
  refine ⟨_,gap_lift hs.power e j,?_⟩
  intro φ P hP hi
  obtain ⟨M,hM⟩ := hP.bound
  have ht : E6Jump.Trace μ m φ := finite_power
    (le_add_of_nonneg_right (inv_nonneg.mpr hm.le)) hi (B:=M)
    (Eventually.of_forall fun x => by rw [← Real.norm_eq_abs]; exact hM _)
  have eq := hs.equation φ P hP ht
  rw [hP.subtract hs.finite hv,real_inner_smul_left] at eq
  have he : (gap a j u - gap a j v) = fun x => j*(u x - v x) := by
    ext x
    rw [Pi.sub_apply,gap,gap]
    ring
  rw [he,real_inner_smul_left,E5Tests.dual]
  simp_rw [mul_assoc j,← Pi.sub_apply]
  rw [integral_const_mul,← E5Tests.dual,eq]
  ring

theorem fractional_pair (hc : 0 < c) (hu : Limited μ u) (hg : Lift bond u G)
    (hw : Cutoff μ c K R z φ) (hP : Lift bond φ P) :
    ⟪G,P⟫ = ∫ x, u x * response μ c φ x ∂μ := by
  have hi : Integrable (gain 2 α₁) μ :=
    gain_int μ (by unfold exponent; linarith [(order_mem E).1,(order_mem E).2]) (by unfold exponent; linarith [(order_mem E).1,(order_mem E).2])
  obtain ⟨B,hB⟩ := hu.2
  rw [translate hc hg hP,move (hw.smooth.of_le (by simp)) hw.compact hi hu.1 hB]

theorem march_estimate (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hc : 0 < c)
    (hA : 0 < A) (hh : 0 < h) (hu : Limited μ D₁)
    (h₀ : ∀ᵐ x ∂μ, x ∈ ball z R → D₁ x ∈ Icc (0:ℝ) A)
    (he : burden μ z R D₁ ≤ A/R^sF)
    (hm : March μ c h W₀ W₁ D₁) (h₁ : Limited μ W₁) (h₂ : Limited μ W₀) :
    E5Tests.dual μ W₀ φ - h*(expense μ c K * (R^dim*A/R^sF)) ≤ E5Tests.dual μ W₁ φ := by
  obtain ⟨G,hG,hv⟩ := hm
  obtain ⟨P,hP⟩ := E6EulerCore.smooth (μ:=μ) (order_mem E)
    hc hw.compact hw.smooth
  have hφ := cutoff_int hw
  have H := hv φ P ⟨hP,hw.compact.exists_bound_of_continuous hw.smooth.continuous⟩ hφ
  rw [fractional_pair hc hu hG hw hP,E5Tests.dual] at H
  simp only [Pi.sub_apply,sub_mul] at H
  rw [integral_sub (h₁.multiply hφ) (h₂.multiply hφ)] at H
  unfold E5Tests.dual
  linarith only [H,mul_le_mul_of_nonneg_left (mass_loss hw hr hc hA hu h₀ he) hh.le]

end

/-! ## The support and sign of the local comparison test -/

section
def defect (d : ℝ) (φ u : E → ℝ) (x : E) := d*φ x - u x

def probe (d : ℝ) (φ ψ u : E → ℝ) (x : E) := ψ x * clip (defect d φ u x)

structure Touch (μ : Measure E) (c K R : ℝ) (z : E) (d : ℝ) (φ ψ u : E → ℝ) : Prop where
  inner : Cutoff μ c K R z φ
  outer : Window μ (orderAt E) c K (R/2) z ψ
  height : 0 ≤ d
  radius : 0 < R
  sign : ∀ᵐ x ∂μ, x ∈ ball z R → 0 ≤ u x

namespace Touch
variable (hw : Touch μ c K R z d φ ψ u)
include hw

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem size (x : E) : probe d φ ψ u x ∈ Icc (0:ℝ) 1 := by
  have he := hw.outer.range x
  exact ⟨mul_nonneg he.1 (clip_range _).1,
    (mul_le_of_le_one_right he.1 (clip_range _).2).trans he.2⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem support (hx : x ∈ ball z R → 0 ≤ u x) (hv : 0 < probe d φ ψ u x) :
    x ∈ ball z (R/2) ∧ 0 < defect d φ u x ∧ probe d φ ψ u x = clip (defect d φ u x) := by
  have h₁ : x ∈ ball z R := by
    by_contra hn
    have h₂ := hw.outer.outside x (by linarith [show R ≤ dist x z from not_lt.mp hn])
    rw [probe,h₂,zero_mul] at hv
    exact (lt_irrefl _ hv)
  have hp : 0 < defect d φ u x := by
    by_contra! hn
    rw [probe,clip_zero hn,mul_zero] at hv
    exact lt_irrefl _ hv
  have hi : x ∈ ball z (R/2) := by
    by_contra hn
    rw [defect,cutoff_zero hw.inner hn,mul_zero] at hp
    linarith [hx h₁]
  exact ⟨hi,hp,by rw [probe,hw.outer.inside _ hi,one_mul]⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem contact (hp : 0 < defect d φ u x) (hn : 0 ≤ u x) :
    0 < probe d φ ψ u x := by
  have hi : x ∈ ball z (R/2) := by
    by_contra hf
    rw [defect,cutoff_zero hw.inner hf,mul_zero] at hp
    linarith
  rw [probe,hw.outer.inside _ hi,one_mul]
  exact clip_pos hp

theorem test (hc : 0 < c) (hg : Lift bond u G) :
    ∃ W, Test bond (probe d φ ψ u) W ∧ Integrable (probe d φ ψ u) μ := by
  obtain ⟨P,hP⟩ := E6EulerCore.smooth (μ:=μ) (order_mem E)
    hc hw.inner.compact hw.inner.smooth
  obtain ⟨Q,hQ⟩ := E6EulerCore.smooth (μ:=μ) (order_mem E)
    hc hw.outer.compact hw.outer.smooth
  obtain ⟨T,hT⟩ := local_test (difference_lift hg hP d) hQ hw.outer.range
  refine ⟨T,hT,?_⟩
  have hi := hw.outer.smooth.continuous.integrable_of_hasCompactSupport
    (μ:=μ) hw.outer.compact
  apply hi.mono' hT.meas.aestronglyMeasurable
  filter_upwards with x
  change ‖probe d φ ψ u x‖ ≤ ψ x
  rw [Real.norm_eq_abs,abs_of_nonneg (hw.size x).1]
  exact mul_le_of_le_one_right (hw.outer.range x).1 (clip_range _).2

end Touch

end

/-! ## Inside and outside contributions at a contact pair -/

section
variable (hw : Touch μ c K R z d φ ψ u)

def reward (z : E) (R d : ℝ) (u : E → ℝ) (y : E) :=
  (ball z R).indicator (fun w => (u w-d)*floorK E R) y - spread E * debit z R u y

namespace Touch
include hw
omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure]

theorem active (hx : x ∈ ball z R → 0 ≤ u x) (hv : 0 < probe d φ ψ u x) :
    reward z R d u x ≤ 0 := by
  obtain ⟨hi,hp,_⟩ := hw.support hx hv
  rw [reward,indicator_of_mem (ball_subset_ball (by linarith [hw.radius] : R/2 ≤ R) hi)]
  apply sub_nonpos.mpr
  apply le_trans _ (mul_nonneg (spread_pos E).le (debit_nonneg z R u x))
  apply mul_nonpos_of_nonpos_of_nonneg _ (floor_pos E hw.radius).le
  rw [defect] at hp
  linarith [mul_le_of_le_one_right hw.height (hw.inner.range x).2]

theorem inactive (hi : x ∈ ball z (R/2)) (hy : y ∈ ball z R → 0 ≤ u y)
    (hn : probe d φ ψ u y = 0) (hne : x ≠ y) :
    reward z R d u y ≤ -defect d φ u y * radial α₁ (x-y) := by
  have hr := hw.radius
  by_cases hy' : y ∈ ball z R
  · have hf : defect d φ u y ≤ 0 := le_of_not_gt fun e => (hw.contact e (hy hy')).ne' hn
    rw [reward,indicator_of_mem hy']
    apply (sub_le_self _ (mul_nonneg (spread_pos E).le (debit_nonneg z R u y))).trans
    apply mul_le_mul _ (inner_lower hr (ball_subset_ball (by linarith : R/2 ≤ R) hi)
      hy' hne) (floor_pos E hr).le (neg_nonneg.mpr hf)
    rw [defect]
    linarith [mul_le_of_le_one_right hw.height (hw.inner.range y).2]
  have ho : y ∉ ball z (R/2) := fun e => hy' (ball_subset_ball (by linarith : R/2 ≤ R) e)
  rw [reward,indicator_of_notMem hy',zero_sub,debit,defect,cutoff_zero hw.inner ho,
    mul_zero,zero_sub,neg_neg,← mul_assoc]
  have hk := far_point hr hy' hi
  have hb := mul_le_mul_of_nonneg_right hk (le_max_right (-u y) 0)
  linarith only [hb,mul_le_mul_of_nonneg_right (le_max_left (-u y) 0) (rad_nn α₁ (x-y))]

theorem compare_pair (hx : x ∈ ball z R → 0 ≤ u x) (hy : y ∈ ball z R → 0 ≤ u y)
    :
    probe d φ ψ u x * reward z R d u y + probe d φ ψ u y * reward z R d u x ≤
      (defect d φ u x - defect d φ u y) *
        (probe d φ ψ u x - probe d φ ψ u y) * radial α₁ (x-y) := by
  rcases (hw.size x).1.eq_or_lt with h₁|h₁ <;> rcases (hw.size y).1.eq_or_lt with h₂|h₂
  · simp [← h₁,← h₂]
  · obtain ⟨hi,hp,_⟩ := hw.support hy h₂
    have hu := hw.inactive hi hx h₁.symm (by rintro rfl; exact h₂.ne h₁)
    rw [show radial α₁ (y-x) = radial α₁ (x-y) by rw [radial,radial,norm_sub_rev]] at hu
    rw [← h₁]
    linarith only [mul_le_mul_of_nonneg_left hu h₂.le,
      mul_nonneg (mul_nonneg h₂.le hp.le) (rad_nn α₁ (x-y))]
  · obtain ⟨hi,hp,_⟩ := hw.support hx h₁
    have hu := hw.inactive hi hy h₂.symm (by rintro rfl; exact h₁.ne h₂)
    rw [← h₂]
    linarith only [mul_le_mul_of_nonneg_left hu h₁.le,
      mul_nonneg (mul_nonneg h₁.le hp.le) (rad_nn α₁ (x-y))]
  apply le_trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₁.le (hw.active hy h₂))
    (mul_nonpos_of_nonneg_of_nonpos h₂.le (hw.active hx h₁)))
  apply mul_nonneg _ (rad_nn _ _)
  rw [(hw.support hx h₁).2.2,(hw.support hy h₂).2.2]
  rcases le_total (defect d φ u x) (defect d φ u y) with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (clip_mono h))
  exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (clip_mono h))

end Touch

end

/-! ## Integrated coercive term with a signed exterior remainder -/

section
variable (hw : Touch μ c K R z d φ ψ u)

theorem reward_int (hu : Limited μ u) (hr : 0 < R) :
    Integrable (reward z R d u) μ ∧
      (∫ y, reward z R d u y ∂μ) =
        ((∫ y in ball z R, u y ∂μ) - d*(R^dim*vol μ))*floorK E R -
          spread E * burden μ z R u := by
  let : IsFiniteMeasure (μ.restrict (ball z R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi := hu.on_ball z R
  have h₁ := (integrable_indicator_iff (μ:=μ) (f:=fun y => (u y-d)*floorK E R)
    (measurableSet_ball (x:=z) (ε:=R))).mpr ((hi.sub (integrable_const d)).mul_const _)
  have h₂ := (debit_int hr hu (z:=z)).const_mul (spread E)
  refine ⟨h₁.sub h₂,?_⟩
  unfold reward burden
  rw [integral_sub h₁ h₂,integral_indicator measurableSet_ball,
    integral_mul_const,integral_sub hi (integrable_const _),setIntegral_const,
    smul_eq_mul,mul_comm _ d,volume_ball μ hr,integral_const_mul]

namespace Touch
include hw

theorem energy_lower (hc : 0 < c) (hu : Limited μ u) (hG : Lift bond (defect d φ u) G)
    (hT : Lift bond (probe d φ ψ u) T) (hi : Integrable (probe d φ ψ u) μ) :
    2*c * (∫ y, reward z R d u y ∂μ) * (∫ x, probe d φ ψ u x ∂μ) ≤ ⟪G,T⟫ := by
  have hr := (reward_int (z:=z) (d:=d) hu hw.radius).1
  obtain ⟨hF,he⟩ := pairing hc hG hT
  have hm : (∫ a, c*(probe d φ ψ u a.1 * reward z R d u a.2 +
        reward z R d u a.1 * probe d φ ψ u a.2) ∂μ.prod μ) ≤
      ∫ a, formC (defect d φ u) (probe d φ ψ u) (orderAt E) c a ∂μ.prod μ := by
    apply integral_mono_ae (((hi.mul_prod hr).add (hr.mul_prod hi)).const_mul _) hF
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw.sign,
      Measure.quasiMeasurePreserving_snd.ae hw.sign] with a ha hb
    have h := hw.compare_pair ha hb
    rw [mul_comm (probe d φ ψ u a.2)] at h
    exact mul_le_mul_of_nonneg_left h hc.le
  rw [he]
  rw [integral_const_mul,integral_add (hi.mul_prod hr) (hr.mul_prod hi),
    integral_prod_mul,integral_prod_mul] at hm
  linarith only [hm]

theorem energy_upper (hc : 0 < c) (hP : Lift bond φ P)
    (hT : Lift bond (probe d φ ψ u) T) (hi : Integrable (probe d φ ψ u) μ) :
    ⟪P,T⟫ ≤ (4:ℝ)^sF*K/R^sF * (∫ x, probe d φ ψ u x ∂μ) := by
  have hv : Limited μ (probe d φ ψ u) := ⟨hT.meas,1,Eventually.of_forall fun x => by
    rw [abs_of_nonneg (hw.size x).1]
    exact (hw.size x).2⟩
  rw [real_inner_comm,fractional_pair hc hv hT hw.inner hP,← integral_const_mul]
  apply integral_mono (hv.multiply (response_int hw.inner)) (hi.const_mul _)
  intro x
  change probe d φ ψ u x * response μ c φ x ≤ (4:ℝ)^sF*K/R^sF * probe d φ ψ u x
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (response_cap hw.inner hw.radius _)) (hw.size _).1

end Touch

end

/-! ## Forcing the comparison defect to vanish on a time step -/

section
variable (hw : Touch μ c K R z d φ ψ u)
namespace Touch
include hw

theorem advance (hh : 0 < h) (hc : 0 < c) (hu : Limited μ u)
    (hm : March μ c h W₀ W₁ u) (h₀ : Limited μ W₀) (h₁ : Limited μ W₁)
    (ht : ∀ᵐ x ∂μ, x ∈ ball z (R/2) → 0 < defect d φ u x → W₁ x - W₀ x ≤ h*L)
    (hs : d*((4:ℝ)^sF*K/R^sF)+L < 2*c*(∫ x, reward z R d u x ∂μ)) :
    ∀ᵐ x ∂μ, x ∈ ball z R → d*φ x ≤ u x := by
  obtain ⟨G,hG,eq⟩ := hm
  obtain ⟨P,hP⟩ := E6EulerCore.smooth (μ:=μ) (order_mem E)
    hc hw.inner.compact hw.inner.smooth
  obtain ⟨T,hT,hi⟩ := hw.test hc hG
  have hlow := hw.energy_lower hc hu (difference_lift hG hP d) hT.toLift hi
  rw [inner_sub_left,real_inner_smul_left] at hlow
  have hupp := hw.energy_upper hc hP hT.toLift hi
  have he : -h*⟪G,T⟫ ≤ h*L * (∫ x, probe d φ ψ u x ∂μ) := by
    rw [← eq _ _ hT hi,E5Tests.dual,← integral_const_mul]
    simp only [Pi.sub_apply,sub_mul]
    apply integral_mono_ae ((h₁.multiply hi).sub (h₀.multiply hi)) (hi.const_mul _)
    filter_upwards [hw.sign,ht] with x hx ht'
    change W₁ x * _ - W₀ x * _ ≤ _
    rw [← sub_mul]
    rcases (hw.size x).1.eq_or_lt with hz|hp
    · rw [← hz,mul_zero,mul_zero]
    obtain ⟨hx',hp',_⟩ := hw.support hx hp
    exact mul_le_mul_of_nonneg_right (ht' hx' hp') hp.le
  have hn : 0 ≤ᵐ[μ] probe d φ ψ u := Eventually.of_forall fun x => (hw.size x).1
  have hh₀ : (∫ x, probe d φ ψ u x ∂μ) = 0 := by
    refine le_antisymm (not_lt.mp fun hp => ?_) (integral_nonneg_of_ae hn)
    linarith only [mul_le_mul_of_nonneg_left hlow hh.le,
      mul_le_mul_of_nonneg_left hupp (mul_nonneg hh.le hw.height),he,
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hs hp) hh]
  filter_upwards [hw.sign,(integral_eq_zero_iff_of_nonneg_ae hn hi).mp hh₀] with x hx hz
  intro hx'
  exact not_lt.mp fun hf => (hw.contact (sub_pos.mpr hf) (hx hx')).ne' hz

end Touch

end

end NonLocalLib.Application.E6Fifth
