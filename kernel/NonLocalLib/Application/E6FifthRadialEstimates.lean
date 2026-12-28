module

public import NonLocalLib.Application.E5ParabolicInverse
public import NonLocalLib.Application.E5ParabolicTest
public import NonLocalLib.Application.E6ContinueWindow
public import NonLocalLib.Application.E6EulerWeakStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Jump estimates for every order between zero and two

The exponent is n + σ. Tail mass scales as R^(−σ), and the same power
controls the cutoff response. The order is carried as a local parameter
so the formulas retain the notation of the order-one estimate in E5.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Fifth
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

/-! ## Mass of the exterior jump kernel for fractional orders -/

section
open E5Parabolic E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E

def vol (μ : Measure E) := μ.real (ball 0 1)

omit [Nontrivial E] [BorelSpace E] in
theorem vol_pos (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < vol μ :=
  ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne

theorem volume_ball (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) (z : E) :
    μ.real (ball z r) = r^dim*vol μ := by
  unfold Measure.real vol
  rw [Measure.addHaar_ball μ _ hr.le,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- Fractional order of the Euler generator. The final theorem instantiates this
locally for arbitrary `σ ∈ (0,2)`, independently of the dimension. -/
class FractionalOrder (E : Type*) where
  val : ℝ
  range : val ∈ Ioo (0:ℝ) 2

abbrev orderAt (E : Type*) [FractionalOrder E] := FractionalOrder.val (E:=E)

theorem order_mem (E : Type*) [FractionalOrder E] : orderAt E ∈ Ioo (0:ℝ) 2 :=
  FractionalOrder.range (E:=E)

variable [FractionalOrder E]
local notation "sF" => orderAt E
local notation "α₁" => exponent E (orderAt E)

def exterior (z : E) (R : ℝ) (x : E) := if x ∈ ball z R then 0 else radial α₁ (x-z)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem exterior_nn (z : E) (R : ℝ) (x : E) : 0 ≤ exterior z R x := by
  unfold exterior
  split
  · exact le_rfl
  exact rad_nn _ _

theorem unit_external (μ : Measure E) [μ.IsAddHaarMeasure] :
    Integrable (exterior (0:E) 1) μ := by
  have hg : Integrable (gain 2 α₁) μ := gain_int μ (by unfold exponent; linarith [(order_mem E).1,(order_mem E).2])
    (by unfold exponent; linarith [(order_mem E).1,(order_mem E).2])
  apply (hg.indicator (measurableSet_ball (x:=(0:E)) (ε:=(1:ℝ))).compl).congr
  filter_upwards with y
  by_cases hy : y ∈ ball (0:E) 1
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hy),exterior,ite_eq_left hy]
  have h₁ : 1 ≤ ‖y‖ := by simpa [mem_ball] using hy
  rw [indicator_of_mem (show y ∈ (ball (0:E) 1)ᶜ from hy),exterior,ite_eq_right hy,sub_zero,gain,
    min_eq_right h₁,Real.one_rpow,mul_one]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem scale_exterior (hr : 0 < r) (z x : E) :
    exterior z r x = r^(-α₁) * exterior (0:E) 1 (r⁻¹ • (x-z)) := by
  have he : ‖r⁻¹ • (x-z)‖ = r⁻¹ * ‖x-z‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have hi : r⁻¹ • (x-z) ∈ ball (0:E) 1 ↔ x ∈ ball z r := by
    rw [mem_ball,dist_zero_right,he,mem_ball,dist_eq_norm,inv_mul_lt_iff₀ hr,mul_one]
  rw [exterior,exterior]
  split_ifs with h₁ h₂ h₃
  · rw [mul_zero]
  · exact (h₂ (hi.mpr h₁)).elim
  · exact (h₁ (hi.mp h₃)).elim
  rw [sub_zero,radial,radial,he,Real.mul_rpow (by positivity) (norm_nonneg _),
    ← mul_assoc,← Real.mul_rpow hr.le (by positivity),mul_inv_cancel₀ hr.ne',Real.one_rpow,one_mul]

def tailC (μ : Measure E) := ∫ y, exterior (0:E) 1 y ∂μ

theorem exterior_integrable (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) (z : E) :
    Integrable (exterior z r) μ := by
  simp_rw [funext (scale_exterior hr z)]
  exact (((unit_external μ).comp_smul (inv_ne_zero hr.ne')).comp_sub_right z).const_mul _

omit [Nontrivial E] in
theorem exterior_mass (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) (z : E) :
    (∫ y, exterior z r y ∂μ) = tailC μ / r^sF := by
  simp_rw [scale_exterior hr z]
  rw [integral_const_mul,integral_sub_right_eq_self (fun y => exterior (0:E) 1 (r⁻¹ • y)) z,
    Measure.integral_comp_inv_smul_of_nonneg μ _ hr.le,smul_eq_mul,← mul_assoc,← Real.rpow_natCast,
    ← Real.rpow_add hr,show -α₁+(dim:ℝ) = -sF by unfold exponent; ring,
    Real.rpow_neg hr.le,tailC,div_eq_inv_mul]

end

/-! ## Inner lower and exterior upper bounds for the jump density -/

section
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

def spread (E : Type*) [FractionalOrder E] [NormedAddCommGroup E] [NormedSpace ℝ E] := (2:ℝ)^(exponent E (orderAt E))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem spread_pos (E : Type*) [FractionalOrder E] [NormedAddCommGroup E] [NormedSpace ℝ E] : 0 < spread E :=
  Real.rpow_pos_of_pos (by norm_num) _

def floorK (E : Type*) [FractionalOrder E] [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) :=
  (spread E * R^finrank ℝ E * R^(orderAt E))⁻¹

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem floor_pos (E : Type*) [FractionalOrder E] [NormedAddCommGroup E] [NormedSpace ℝ E] (hr : 0 < R) :
    0 < floorK E R := by unfold floorK; have := spread_pos E; positivity

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem inner_lower (hr : 0 < R) (hx : x ∈ ball z R) (hy : y ∈ ball z R) (hne : x ≠ y) :
    floorK E R ≤ radial α₁ (x-y) := by
  have h₁ : ‖x-y‖ ≤ 2*R := by
    rw [← dist_eq_norm]
    linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y z]
  have h₂ : 0 ≤ α₁ := by unfold exponent; have := (order_mem E).1; positivity
  apply le_trans _ (Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr hne)
      h₁ (neg_nonpos.mpr h₂))
  rw [Real.rpow_neg (by positivity),Real.mul_rpow (by positivity) hr.le,floorK,spread,
    exponent,Real.rpow_add hr,Real.rpow_natCast,mul_assoc]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem far_upper {v : E} (hr : 0 < R) (hx : x ∉ ball z R)
    (hd : dist x z ≤ 2*‖v‖) : radial α₁ v ≤ spread E * exterior z R x := by
  have hl : R ≤ dist x z := not_lt.mp hx
  have h₂ : 0 ≤ α₁ := by unfold exponent; have := (order_mem E).1; positivity
  have ht := Real.rpow_le_rpow_of_nonpos (hr.trans_le hl) hd (neg_nonpos.mpr h₂)
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    dist_eq_norm] at ht
  rw [exterior,ite_eq_right hx,radial,radial,spread]
  exact (inv_mul_le_iff₀ (by positivity)).mp ht

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem far_point (hr : 0 < R) (hx : x ∉ ball z R) (hy : y ∈ ball z (R/2)) :
    radial α₁ (y-x) ≤ spread E * exterior z R x := by
  refine far_upper hr hx ?_
  rw [← dist_eq_norm]
  linarith [mem_ball.mp hy,show R ≤ dist x z from not_lt.mp hx,dist_triangle x y z,dist_comm y x]

end

/-! ## Propagation of the adverse part of the exterior pressure -/

section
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

def Limited {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : X → ℝ) : Prop :=
  Measurable u ∧ ∃ B, E6StepMoment.Cap μ u B

def debit (z : E) (R : ℝ) (u : E → ℝ) (x : E) := exterior z R x * max (-u x) 0
def burden (μ : Measure E) (z : E) (R : ℝ) (u : E → ℝ) := ∫ x, debit z R u x ∂μ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
omit [FractionalOrder E] in
theorem Limited.gap (hu : Limited μ u) (e j : ℝ) : Limited μ (gap e j u) := by
  obtain ⟨hm,B,hb⟩ := hu
  refine ⟨measurable_const.mul (hm.sub measurable_const),|j| * (B + |e|),?_⟩
  filter_upwards [hb] with y hy
  rw [E5Parabolic.gap,abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add_left hy _)) (abs_nonneg _)

omit [BorelSpace E] [Nontrivial E] in
omit [FractionalOrder E] in
theorem Limited.on_ball (hu : Limited μ u) (z : E) (R : ℝ) : IntegrableOn u (ball z R) μ := by
  let : IsFiniteMeasure (μ.restrict (ball z R)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨hm,B,hb⟩ := hu
  apply (integrable_const B).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae hb] with y hy
  rwa [Real.norm_eq_abs]

theorem debit_int (hr : 0 < R) (hu : Limited μ u) : Integrable (debit z R u) μ := by
  obtain ⟨hm,B,hb⟩ := hu
  apply (exterior_integrable μ hr z).mul_bdd
    ((hm.neg.max measurable_const).aestronglyMeasurable) (c:=B)
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((neg_le_abs _).trans hx) ((abs_nonneg _).trans hx)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem debit_nonneg (z : E) (R : ℝ) (u : E → ℝ) (x : E) : 0 ≤ debit z R u x :=
  mul_nonneg (exterior_nn _ _ _) (le_max_right _ _)

theorem shift_burden (hR : 0 < R) (hr : 0 < r) (hu : Limited μ u) (hv : Limited μ v)
    (h₀ : ∀ᵐ x ∂μ, x ∈ ball z R → 0 ≤ u x)
    (hd : 0 ≤ d) (he : ∀ᵐ x ∂μ, u x - d ≤ v x) :
    burden μ z r v ≤ burden μ z R u + d * (tailC μ / r^sF) := by
  unfold burden
  rw [← exterior_mass μ hr z,← integral_const_mul,
    ← integral_add (debit_int hR hu) ((exterior_integrable μ hr z).const_mul _)]
  apply integral_mono_ae (debit_int hr hv)
    ((debit_int hR hu).add ((exterior_integrable μ hr z).const_mul _))
  filter_upwards [h₀,he] with x hx hx'
  change debit z r v x ≤ debit z R u x + d * exterior z r x
  have ht := exterior_nn z r x
  by_cases hi : x ∈ ball z R
  · apply le_add_of_nonneg_of_le (debit_nonneg _ _ _ _)
    rw [debit,mul_comm d]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith [hx hi]) hd) ht
  by_cases hj : x ∈ ball z r
  · rw [debit,exterior,ite_eq_left hj,zero_mul]
    exact add_nonneg (debit_nonneg _ _ _ _) (mul_nonneg hd le_rfl)
  have he' : exterior z R x = exterior z r x := by
    rw [exterior,exterior,ite_eq_right hi,ite_eq_right hj]
  rw [debit,debit,he',mul_comm d,← mul_add]
  apply mul_le_mul_of_nonneg_left _ ht
  exact max_le (by linarith [le_max_left (-u x) 0]) (add_nonneg (le_max_right _ _) hd)

end

/-! ## Localization and exterior decay of the fractional Laplacian of a cutoff -/

section
open E6Continue.Linear E6StepMoment
open E5Parabolic E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
variable [FractionalOrder E]
local notation "sF" => orderAt E
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E (orderAt E)

abbrev Cutoff (μ : Measure E) (c K R : ℝ) (z : E) (φ : E → ℝ) :=
  Window μ (orderAt E) c K (R/4) z φ

abbrev response (μ : Measure E) (c : ℝ) (φ : E → ℝ) := E6Conservation.image μ α₁ c φ

theorem cutoffs (μ : Measure E) [μ.IsAddHaarMeasure] (c : ℝ) :
    ∃ K > (0:ℝ), ∀ R > (0:ℝ), ∀ z : E, ∃ φ, Cutoff μ c K R z φ := by
  obtain ⟨K,hK,h⟩ := windows μ (order_mem E) c
  exact ⟨K,hK,fun R hR => h _ (by positivity)⟩

section
variable (h : Cutoff μ c K R z φ)
include h

omit [Nontrivial E] [μ.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem cutoff_zero (hx : x ∉ ball z (R/2)) : φ x = 0 :=
  h.outside x (by linarith [show R/2 ≤ dist x z from not_lt.mp hx])

omit [Nontrivial E] [μ.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem response_cap (hr : 0 < R) (x : E) : |response μ c φ x| ≤ (4:ℝ)^sF*K/R^sF := by
  apply (h.flux x).trans_eq
  rw [Real.rpow_neg (by positivity),Real.div_rpow hr.le (by norm_num), inv_div]
  ring

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem cutoff_int : Integrable φ μ :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

theorem response_int : Integrable (response μ c φ) μ :=
  (image_control (h.smooth.of_le (by simp)) h.compact
    (fun y => (abs_of_nonneg (h.range y).1).trans_le (h.range y).2)
    (gain_int μ (by unfold exponent; linarith [(order_mem E).1,(order_mem E).2] : (dim:ℝ) < α₁)
      (by unfold exponent; linarith [(order_mem E).1,(order_mem E).2])) c).1

theorem cut_mass (hr : 0 < R) :
    (R/4)^dim * vol μ ≤ (∫ y, φ y ∂μ) ∧ (∫ y, φ y ∂μ) ≤ R^dim * vol μ := by
  have lo := h.range
  have hi := cutoff_int h
  constructor
  · rw [← volume_ball μ (by positivity : 0 < R/4) z]
    apply le_trans _ (setIntegral_le_integral (s:=ball z (R/4)) hi (Eventually.of_forall (fun x => (lo x).1)))
    have he : (∫ y in ball z (R/4), φ y ∂μ) = ∫ _ in ball z (R/4), (1:ℝ) ∂μ :=
      setIntegral_congr_fun measurableSet_ball (fun y hy => h.inside y hy)
    rw [he,setIntegral_const,smul_eq_mul,mul_one]
  rw [← volume_ball μ hr z,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=ball z R) (fun x hx => cutoff_zero h (fun e => hx (ball_subset_ball (by linarith : R/2 ≤ R) e)))]
  have := MeasureTheory.isFiniteMeasure_restrict.mpr
    (show μ (ball z R) ≠ ⊤ from measure_ball_lt_top.ne)
  apply (integral_mono hi.restrict (integrable_const (1:ℝ)) (fun x => (lo x).2)).trans_eq
  rw [setIntegral_const,smul_eq_mul,mul_one]

end

end

/-! ## Pointwise response beyond the outer ball -/

section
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

omit [μ.IsAddHaarMeasure] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem outside_kernel (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hx : x ∉ ball z R)
    (v : E) :
    |radial α₁ v * second φ x v| ≤
      spread E * exterior z R x * (φ (x+v) + φ (x-v)) := by
  have ho := cutoff_zero hw (show x ∉ ball z (R/2) from
    fun hy => hx (ball_subset_ball (by linarith : R/2 ≤ R) hy))
  have h₁ : ∀ y ∈ ball z (R/2), dist y x = ‖v‖ →
      radial α₁ v ≤ spread E * exterior z R x := by
    intro y hy he
    have := far_point hr hx hy
    rw [radial,← dist_eq_norm,he] at this
    exact this
  have ht (y) (he : dist y x = ‖v‖) :
      radial α₁ v * φ y ≤ spread E * exterior z R x * φ y := by
    by_cases hy : y ∈ ball z (R/2)
    · exact mul_le_mul_of_nonneg_right (h₁ y hy he) (hw.range y).1
    rw [cutoff_zero hw hy,mul_zero,mul_zero]
  have hn : second φ x v ≤ 0 := by
    rw [second,ho]
    linarith [(hw.range (x+v)).1,(hw.range (x-v)).1]
  rw [abs_mul,abs_of_nonneg (rad_nn _ _),abs_of_nonpos hn,second,ho]
  have ha := ht (x+v) (by rw [dist_eq_norm,add_sub_cancel_left])
  have hb := ht (x-v) (by rw [dist_eq_norm,sub_sub_cancel_left,norm_neg])
  linarith only [ha,hb]

theorem outside (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hc : 0 < c) (hx : x ∉ ball z R) :
    response μ c φ x ≤ 0 ∧
    |response μ c φ x| ≤ (2*c*spread E * (R^dim*vol μ)) * exterior z R x := by
  have ho := cutoff_zero hw (show x ∉ ball z (R/2) from
    fun hy => hx (ball_subset_ball (by linarith : R/2 ≤ R) hy))
  unfold response E6Conservation.image
  constructor
  · apply mul_nonpos_of_nonneg_of_nonpos hc.le
    apply integral_nonpos
    intro v
    apply mul_nonpos_of_nonneg_of_nonpos (rad_nn _ _)
    rw [second,ho]
    linarith [(hw.range (x+v)).1,(hw.range (x-v)).1]
  have hi := cutoff_int hw
  have hM := ((hi.comp_add_left x).add (hi.comp_sub_left x)).const_mul
    (spread E * exterior z R x)
  rw [abs_mul,abs_of_pos hc,← Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le hM (Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs]
      exact outside_kernel hw hr hx y))) hc.le).trans
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (hi.comp_add_left x) (hi.comp_sub_left x),
    integral_add_left_eq_self,integral_sub_left_eq_self]
  have he := exterior_nn z R x
  have hs := spread_pos E
  linarith only [mul_le_mul_of_nonneg_left (cut_mass hw hr).2
    (by positivity : 0 ≤ 2*c*spread E*exterior z R x)]

end

/-! ## Uniform loss of localized mass under a controlled adverse tail -/

section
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

def expense (μ : Measure E) (c K : ℝ) := ((4:ℝ)^sF*K+2*c*spread E)*vol μ

omit [BorelSpace E] [Nontrivial E] in
theorem expense_pos (μ : Measure E) [μ.IsAddHaarMeasure] (hc : 0 < c) (hK : 0 < K) :
    0 < expense μ c K := by
  have h₁ := spread_pos E
  have h₂ := vol_pos μ
  unfold expense
  positivity

omit [NormedSpace ℝ E] [NormedAddCommGroup E] [BorelSpace E]
    [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
omit [FractionalOrder E] in
theorem Limited.multiply (hu : Limited μ u) (hv : Integrable v μ) :
    Integrable (fun x => u x * v x) μ := by
  obtain ⟨hm,B,hb⟩ := hu
  exact hv.bdd_mul hm.aestronglyMeasurable (c:=B) (by simpa [Cap,Real.norm_eq_abs] using hb)

theorem mass_loss (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hc : 0 < c)
    (hA : 0 < A) (hu : Limited μ u)
    (h₀ : ∀ᵐ x ∂μ, x ∈ ball z R → u x ∈ Icc (0:ℝ) A)
    (he : burden μ z R u ≤ A/R^sF) :
    (∫ x, u x * response μ c φ x ∂μ) ≤ expense μ c K * (R^dim*A/R^sF) := by
  let B := 2*c*spread E * (R^dim * vol μ)
  have hv := vol_pos μ
  have hS := spread_pos E
  have hB : 0 < B := by unfold B; positivity
  have hi := (hu.multiply (response_int hw))
  have hm := (integrable_indicator_iff measurableSet_ball).mpr
    (show IntegrableOn (fun _ => A*((4:ℝ)^sF*K/R^sF)) (ball z R) μ from
      integrableOn_const measure_ball_lt_top.ne)
  apply (integral_mono_ae hi (hm.add ((debit_int hr hu (z:=z)).const_mul B)) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add hm ((debit_int hr hu (z:=z)).const_mul B),integral_indicator measurableSet_ball,
      setIntegral_const,smul_eq_mul,volume_ball μ hr,integral_const_mul]
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hB.le))
    unfold B expense
    exact le_of_eq (by ring)
  filter_upwards [h₀] with x hx
  change u x * response μ c φ x ≤ (ball z R).indicator (fun _ => A*((4:ℝ)^sF*K/R^sF)) x +
    B * debit z R u x
  by_cases hx' : x ∈ ball z R
  · rw [indicator_of_mem hx']
    apply le_add_of_le_of_nonneg _ (mul_nonneg hB.le (debit_nonneg _ _ _ _))
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) (hx hx').1).trans
    exact mul_le_mul (hx hx').2 (response_cap hw hr x) (abs_nonneg _) hA.le
  rw [indicator_of_notMem hx',zero_add,debit,← mul_assoc,mul_comm (B * _)]
  obtain ⟨h₁,h₂⟩ := outside hw hr hc hx'
  have h₃ : u x * response μ c φ x = (-u x) * |response μ c φ x| := by
    rw [abs_of_nonpos h₁,neg_mul_neg]
  rw [h₃]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left h₂ (le_max_right _ _))

end

end NonLocalLib.Application.E6Fifth
