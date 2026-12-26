module

public import NonLocalLib.Application.G8ContinueSobolev
public import NonLocalLib.Kernel.Campanato
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local estimate at a label
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}
open Real NonLocalLib.Kernel.Campanato
variable [Nontrivial E] {Ω : Set E} {u v γ : E → ℝ} {G H : E → E →L[ℝ] ℝ}
  {s a L R : ℝ}


/-- A lower bound γ(x) ≥ r⁻ᵅ / L on every concentric ball. -/
structure Label (μ : Measure E) (Ω : Set E) (γ : E → ℝ) (z : E) (a L R : ℝ) : Prop where
  positive : 0 < R
  majorant : 0 < L
  interior : ball z R ⊆ Ω
  singular : ∀ r, 0 < r → r ≤ R → ∀ᵐ x ∂μ.restrict (ball z r), 1 ≤ L * r^a * γ x

def energy (μ : Measure E) (Ω : Set E) (γ : E → ℝ) (G : E → E →L[ℝ] ℝ) :=
  ∫ x in Ω, γ x * ‖G x‖^2 ∂μ

def size (μ : Measure E) (Ω : Set E) (u : E → ℝ) := √(∫ x in Ω, u x^2 ∂μ)

structure Weighted (μ : Measure E) (Ω : Set E) (γ : E → ℝ) (u : E → ℝ)
    (G : E → E →L[ℝ] ℝ) : Prop extends H1 μ Ω u G where
  nonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x
  integrable : IntegrableOn (fun x => γ x * ‖G x‖^2) Ω μ

def order (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) :=
  (a + 2 - (finrank ℝ E : ℝ)) / 2

def unit (μ : Measure E) := μ.real (ball 0 1)

def capacity (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℝ) :=
  64 * 2 ^ finrank ℝ E * L

def scale (μ : Measure E) (L : ℝ) :=
  √(capacity E L * 4 ^ finrank ℝ E / unit μ)

omit [Nontrivial E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Weighted.energy_nonneg (h : Weighted μ Ω γ u G) : 0 ≤ energy μ Ω γ G := by
  apply integral_nonneg_of_ae
  filter_upwards [h.nonneg] with x hx using mul_nonneg hx (sq_nonneg _)

omit [Nontrivial E] [BorelSpace E] in
theorem unit_pos (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < unit μ :=
  pos μ 0 one_pos

theorem volume_formula (μ : Measure E) [μ.IsAddHaarMeasure] (z : E) (hr : 0 < r) :
    μ.real (ball z r) = r ^ finrank ℝ E * unit μ := by
  unfold Measure.real unit
  rw [Measure.addHaar_ball _ _ hr.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

omit [NormedSpace ℝ E] [Nontrivial E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Label.subset (Z : Label μ Ω γ z a L R) (h : r ≤ R) : ball z r ⊆ Ω :=
  (ball_subset_ball h).trans Z.interior

omit [Nontrivial E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem gradient_estimate (Z : Label μ Ω γ z a L R) (U : Weighted μ Ω γ u G)
    (hr : 0 < r) (hR : r ≤ R) :
    (∫ x in ball z r, ‖G x‖^2 ∂μ) ≤ L * r^a * energy μ Ω γ G := by
  have hb := Z.subset hR
  have hm : 0 ≤ L * r^a := mul_nonneg Z.majorant.le (rpow_nonneg hr.le _)
  have hv : 0 ≤ᵐ[μ.restrict Ω] fun x => γ x * ‖G x‖^2 := by
    filter_upwards [U.nonneg] with x hx using mul_nonneg hx (sq_nonneg _)
  apply LE.le.trans _ (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set U.integrable hv hb.eventuallySubset) hm)
  rw [← integral_const_mul]
  refine integral_mono_ae (restrict_square U.grad hb).norm.integrable_sq
    ((U.integrable.mono_set hb).const_mul _) ?_
  filter_upwards [Z.singular r hr hR] with x hx
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) hx

omit [Nontrivial E] in
theorem weighted_oscillation (Z : Label μ Ω γ z a L R) (U : Weighted μ Ω γ u G)
    (hr : 0 < r) (hR : r ≤ R) :
    (∫ x in ball z r, (u x - mean μ z r u)^2 ∂μ) ≤
      capacity E L * r^(a+2) * energy μ Ω γ G := by
  apply (oscillation U.toH1 (Z.subset hR) hr).trans
  apply (mul_le_mul_of_nonneg_left (gradient_estimate Z U hr hR) (by positivity :
    (0:ℝ) ≤ 64 * 2 ^ finrank ℝ E * r^2)).trans_eq
  unfold capacity
  rw [rpow_add hr,rpow_two]
  ring

theorem jump_bound (Z : Label μ Ω γ z a L R) (U : Weighted μ Ω γ u G)
    (hs : 0 < s) (hsr : s ≤ r) (hrs : r ≤ 4*s) (hR : r ≤ R) :
    dist (mean μ z s u) (mean μ z r u) ≤
      scale μ L * √(energy μ Ω γ G) * r ^ order E a := by
  have hr := hs.trans_le hsr
  let := finite μ z r
  let := finite μ z s
  have h := restrict_square U.value (Z.subset hR)
  let c := mean μ z r u
  have hu : MemLp (fun x => u x - c) 2 (μ.restrict (ball z r)) := h.sub (memLp_const c)
  have hi := square_mean (restrict_square hu (ball_subset_ball hsr)) hs
  rw [shift ((restrict_square h (ball_subset_ball hsr)).integrable (by norm_num)) hs] at hi
  have hh := hi.trans ((setIntegral_mono_set hu.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _) (ball_subset_ball hsr).eventuallySubset).trans
      (weighted_oscillation Z U hr hR))
  have hp := unit_pos μ
  have hl := Z.majorant
  have hm : 0 < capacity E L := by unfold capacity; positivity
  have hv := U.energy_nonneg
  have hz : 0 < r ^ finrank ℝ E / 4 ^ finrank ℝ E * unit μ := by positivity
  have hq : r ^ finrank ℝ E / 4 ^ finrank ℝ E * unit μ ≤ μ.real (ball z s) := by
    rw [volume_formula μ z hs, ←div_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) hp.le
  rw [Real.dist_eq]
  apply le_of_sq_le_sq _ (by unfold scale; positivity)
  rw [sq_abs,mul_pow,mul_pow, Real.sq_sqrt hv, scale, Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ hz
  refine (mul_le_mul_of_nonneg_right hq (sq_nonneg _)).trans (hh.trans_eq ?_)
  rw [←Real.rpow_mul_natCast hr.le, show order E a * (↑(2:ℕ) : ℝ) =
    a+2 - finrank ℝ E by unfold order; push_cast; ring,Real.rpow_sub hr,Real.rpow_natCast]
  field_simp

end NonLocalLib.Application.G8.Balls
