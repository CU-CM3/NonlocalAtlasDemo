module

public import NonLocalLib.Application.G8InteriorFirst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local L¹ control of the smoothing and the correction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}
local notation "dim" => finrank ℝ E

def amount (μ : Measure E) (g : E → Y) (r : ℝ) (x : E) :=
  ∫ y in ball x r, ‖g y‖ ∂μ

omit [InnerProductSpace ℝ E] [NormedSpace ℝ Y] in
theorem amount_nonneg (μ : Measure E) (g : E → Y) (r : ℝ) (x : E) :
    0 ≤ amount μ g r x := integral_nonneg fun _ => norm_nonneg _

omit [InnerProductSpace ℝ E] [NormedSpace ℝ Y] in
theorem amount_mono (hg : Integrable g μ) (h : ball x r ⊆ ball y s) :
    amount μ g r x ≤ amount μ g s y :=
  setIntegral_mono_set hg.norm.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ => @h _)

theorem val_bound (hg : Integrable g μ) (hr : 0 < r) (x : E)
    (hM : ∀ z : E, ‖weight z‖ ≤ M) :
    ‖avg μ g r x‖ ≤ (r^dim)⁻¹ * (M * amount μ g r x) := by
  rw [avg,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=ball x r) (fun y hy => by rw [weight_kernel.out hr hy,zero_smul]),
    amount,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hg.norm.integrableOn.const_mul M)
  exact Eventually.of_forall fun y => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

theorem wave_bound (h : Kernel P) (hf : Integrable F μ) (hr : 0 < r)
    (x : E) (hM : ∀ z, ‖P z‖ ≤ M) :
    ‖wave μ P F r x‖ ≤ (r^dim)⁻¹ * (M * amount μ F r x) := by
  rw [wave,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=ball x r) (fun y hy => by rw [h.out hr hy,smul_zero]),
    amount,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.norm.integrableOn.const_mul M)
  exact Eventually.of_forall fun y => by
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

omit [InnerProductSpace ℝ E] [NormedSpace ℝ Y] in
theorem source_amount (hg : Integrable g μ) (hf : Integrable F μ)
    (hs : ∀ᵐ y ∂μ.restrict Ω, ‖F y‖ ≤ K * ‖g y‖) (hb : ball x r ⊆ Ω) :
    amount μ F r x ≤ K * amount μ g r x := by
  unfold amount
  rw [← integral_const_mul]
  exact integral_mono_ae hf.norm.integrableOn (hg.norm.const_mul K).integrableOn
    (hs.filter_mono (ae_mono (Measure.restrict_mono hb le_rfl)))

end NonLocalLib.Application.G8.Interior
