module

public import NonLocalLib.Application.E6MildTests
public import NonLocalLib.Application.E6Dissipation
public import NonLocalLib.Kernel.ImplicitEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Every backward Euler step decreases the p-th moment

Use bounded Lipschitz truncations of the signed power of the pressure
to test the actual equation. The endpoint p = 1 follows by order
contraction against the zero step. The data and outputs may have either
sign, and the jump measure need not be finite.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6StepMoment
open Filter Set MeasureTheory Topology Real E5Tests E6Dissipation
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {u f w : X → ℝ} {p m h B a : ℝ} {G : Energy κ}

def Cap (μ : Measure X) (u : X → ℝ) (B : ℝ) : Prop := ∀ᵐ x ∂μ, |u x| ≤ B
def mass (μ : Measure X) (p : ℝ) (u : X → ℝ) := ∫ x, |u x|^p ∂μ

theorem bound (u : bounded μ) : ∃ B > (0:ℝ), Cap μ (u.val : X → ℝ) B := by
  have h : MemLp (u.val : X → ℝ) ∞ μ := u.property
  have hb := h.eLpNorm_lt_top
  rw [eLpNorm_exponent_top h.aestronglyMeasurable] at hb
  refine ⟨(eLpNormEssSup (u.val : X → ℝ) μ).toReal + 1,by positivity,?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := (u.val : X → ℝ)) (μ := μ)] with x hx
  have hh := ENNReal.toReal_mono hb.ne hx
  rw [toReal_eNorm,Real.norm_eq_abs] at hh
  exact hh.trans (le_add_of_nonneg_right zero_le_one)

theorem finite_power (hp : 1 ≤ p) (hu : Integrable u μ) (hB : Cap μ u B) :
    Integrable (fun x => |u x|^p) μ := by
  apply (hu.abs.mul_const (B^(p-1))).mono'
    (hu.abs.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
  filter_upwards [hB] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
  rcases hp.eq_or_lt with he|he
  · rw [← he,rpow_one,sub_self,rpow_zero,mul_one]
  rw [PowerTest.split_power he (abs_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) hx (sub_nonneg.mpr hp))
    (abs_nonneg _)

theorem zero_step (μ : Measure X) (κ : Measure (X × X)) (m h : ℝ) (hm : 0 < m) :
    E6Jump.Step μ κ m h 0 0 0 := by
  refine ⟨integrable_zero _ _ _,⟨?_,?_⟩,?_,?_⟩
  · simp only [Function.comp_def,Pi.zero_apply,pressure_zero]
    exact measurable_const
  · filter_upwards [Lp.coeFn_zero ℝ 2 κ] with z hz
    simp only [hz,inc,Function.comp_apply,Pi.zero_apply,pressure_zero,sub_zero]
  · simp only [E6Jump.Trace,Function.comp_apply,Pi.zero_apply,pressure_zero,abs_zero,
      zero_rpow (E6Jump.q_pos hm).ne']
    exact integrable_zero _ _ _
  intro w W _ _
  rw [sub_self,smul_zero,inner_zero_left,neg_zero]

theorem step_one (hs : E6Jump.Step μ κ m h u f G) (hf : Integrable f μ)
    (hm : 0 < m) (hh : 0 < h) : mass μ 1 u ≤ mass μ 1 f := by
  have hz := zero_step μ κ m h hm
  have ht := add_le_add (hs.gap hz hm hh hf hz.finite) (hz.gap hs hm hh hz.finite hf)
  rw [← OrderGap.sum hs.finite hz.finite,← OrderGap.sum hf hz.finite] at ht
  simpa only [mass,rpow_one,OrderGap.distance,Pi.zero_apply,sub_zero] using ht

def approx (a : ℝ) (N n : ℕ) (x : ℝ) := trim a n (clip N x)

theorem approx_test (hs : E6Jump.Step μ κ m h u f G) (ha : 0 < a) (N n : ℕ) :
    ∃ P, Test κ (approx a N n ∘ pressure m ∘ u) P ∧ 0 ≤ ⟪G,P⟫ := by
  have hb (r : ℝ) : |clip N r| ≤ (N:ℝ) := by
    rw [clip,abs_le]
    exact ⟨le_min (le_max_right _ _) (neg_le_self (Nat.cast_nonneg N)),min_le_right _ _⟩
  obtain ⟨C,hC,h⟩ := trim_local ha n N
  have hc : Continuous (approx a N n) := by
    unfold approx trim clip
    fun_prop
  have hl (r s : ℝ) : |approx a N n r - approx a N n s| ≤ C*|r-s| :=
    (h _ _ (hb _) (hb _)).trans (mul_le_mul_of_nonneg_left (clip_diff N r s) hC)
  have he (r : ℝ) : ‖approx a N n r‖ ≤ (N:ℝ)^a := by
    rw [Real.norm_eq_abs]
    exact (trim_size ha n _).trans (rpow_le_rpow (abs_nonneg _) (hb r) ha.le)
  obtain ⟨P,hP⟩ := hs.power.compose _ hc C hC hl ⟨_,he⟩
  refine ⟨P,hP,?_⟩
  have mono : Monotone (approx a N n) := fun _ _ h' =>
    trim_mono ha n (min_le_min (max_le_max h' le_rfl) le_rfl)
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hs.power.rep,hP.rep] with z hz hw
  rw [Real.inner_apply,hz,hw]
  rcases le_total (pressure m (u z.2)) (pressure m (u z.1)) with h'|h'
  · exact mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr (mono h'))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h') (sub_nonpos.mpr (mono h'))

theorem approx_trace (hs : E6Jump.Step μ κ m h u f G) (hm : 0 < m) (ha : 0 < a)
    {N n : ℕ} {P : Energy κ} (hw : Test κ (approx a N n ∘ pressure m ∘ u) P) :
    E6Jump.Trace μ m (approx a N n ∘ pressure m ∘ u) := by
  have hb (r : ℝ) : |clip N r| ≤ (N:ℝ) := by
    rw [clip,abs_le]
    exact ⟨le_min (le_max_right _ _) (neg_le_self (Nat.cast_nonneg N)),min_le_right _ _⟩
  obtain ⟨C,hC,h⟩ := trim_local ha n N
  have hl (r s : ℝ) : |approx a N n r - approx a N n s| ≤ C*|r-s| :=
    (h _ _ (hb _) (hb _)).trans (mul_le_mul_of_nonneg_left (clip_diff N r s) hC)
  have hz : approx a N n 0 = 0 := by
    rw [approx,clip_same _ (by rw [abs_zero]; exact Nat.cast_nonneg _),
      trim_zero _ _ (by rw [abs_zero]; exact (E6Dissipation.ε_pos _).le)]
  apply hs.trace.dominated hm hw.meas hC
  intro x
  simpa only [hz,sub_zero,Function.comp_apply] using hl (pressure m (u x)) 0

theorem pairing_limit (hs : E6Jump.Step μ κ m h u f G) (hw : Integrable w μ)
    (hm : 0 < m) (ha : 0 < a) {N : ℕ} (hb : Cap μ u B) (hn : B^m ≤ N) :
    Integrable (fun x => w x * pressure (m*a) (u x)) μ ∧
    Tendsto (fun n => E5Tests.dual μ w (approx a N n ∘ pressure m ∘ u))
      atTop (𝓝 (∫ x, w x * pressure (m*a) (u x) ∂μ)) := by
  let F := fun n x => w x * approx a N n (pressure m (u x))
  have hi (n : ℕ) : Integrable (F n) μ := by
    obtain ⟨P,hP,_⟩ := approx_test hs ha N n
    exact hP.pair hw
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (w x*pressure (m*a) (u x))) := by
    filter_upwards [hb] with x hx
    have h : |pressure m (u x)| ≤ N := by
      rw [size hm]
      exact (rpow_le_rpow (abs_nonneg _) hx hm.le).trans hn
    simp only [F,approx,clip_same _ h,← iterate_power hm ha]
    exact (trim_lim ha _).const_mul _
  have bound (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ |w x| * (B^m)^a := by
    filter_upwards [hb] with x hx
    have h : |pressure m (u x)| ≤ B^m :=
      (size hm _).trans_le (rpow_le_rpow (abs_nonneg _) hx hm.le)
    unfold F
    rw [Real.norm_eq_abs,abs_mul,approx,clip_same _ (h.trans hn)]
    exact mul_le_mul_of_nonneg_left
      ((trim_size ha _ _).trans (rpow_le_rpow (abs_nonneg _) h ha.le)) (abs_nonneg _)
  have hd := hw.abs.mul_const ((B^m)^a)
  refine ⟨?_,tendsto_integral_of_dominated_convergence _ (fun n => (hi n).aestronglyMeasurable)
    hd bound hl⟩
  have h₁ : Measurable (fun x => pressure (m*a) (u x)) := by
    simp only [← iterate_power hm ha]
    have h₂ : Measurable (pressure a) := by unfold pressure; fun_prop
    exact h₂.comp hs.power.meas
  apply hw.mul_bdd h₁.aestronglyMeasurable (c := B^(m*a))
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,size (mul_pos hm ha)]
  exact rpow_le_rpow (abs_nonneg _) hx (mul_pos hm ha).le

theorem decrease (hs : E6Jump.Step μ κ m h u f G) (hf : Integrable f μ)
    (hm : 0 < m) (hh : 0 < h) (hp : 1 ≤ p) (hu : Cap μ u B)
    {D : ℝ} (hd : Cap μ f D) : mass μ p u ≤ mass μ p f := by
  rcases hp.eq_or_lt with he|he
  · rw [← he]
    exact step_one hs hf hm hh
  let a := (p-1)/m
  have ha : 0 < a := div_pos (sub_pos.mpr he) hm
  obtain ⟨N,hN⟩ := exists_nat_ge (B^m)
  obtain ⟨hi,hl⟩ := pairing_limit hs hs.finite hm ha hu hN
  obtain ⟨hj,hr⟩ := pairing_limit hs hf hm ha hu hN
  have hle := le_of_tendsto_of_tendsto' hl hr (fun n => by
    obtain ⟨P,hP,hpos⟩ := approx_test hs ha N n
    rw [← sub_nonpos,hs.equation _ _ hP (approx_trace hs hm ha hP),real_inner_smul_left]
    exact neg_nonpos.mpr (mul_nonneg hh.le hpos))
  have ha' : m*a = p-1 := mul_div_cancel₀ _ hm.ne'
  have h₀ : 0 < p := zero_lt_one.trans he
  rw [← sub_nonpos,mass,mass,← integral_sub (finite_power hp hs.finite hu)
    (finite_power hp hf hd)]
  have ht : (∫ x, (u x * pressure (m*a) (u x) - f x * pressure (m*a) (u x)) ∂μ) ≤ 0 := by
    rw [integral_sub hi hj]
    exact sub_nonpos.mpr hle
  apply le_trans _ (mul_nonpos_of_nonneg_of_nonpos h₀.le ht)
  rw [← integral_const_mul]
  apply integral_mono ((finite_power hp hs.finite hu).sub (finite_power hp hf hd))
    ((hi.sub hj).const_mul p)
  intro x
  have h := ImplicitFlow.support (sub_pos.mpr he) (u x) (f x)
  rw [potential,potential,sub_add_cancel,← sub_div,div_le_iff₀ h₀] at h
  simp only [Pi.sub_apply,ha']
  exact h.trans_eq (by ring)

#print axioms decrease

end NonLocalLib.Application.E6StepMoment
