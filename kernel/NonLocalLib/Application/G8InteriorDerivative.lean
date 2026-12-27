module

public import NonLocalLib.Application.G8InteriorKernels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating the compact convolutions against merely integrable data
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
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}
variable [FiniteDimensional ℝ E]
local notation "dim" => finrank ℝ E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem center_deriv (h : Kernel P) (x y : E) (r : ℝ) :
    HasFDerivAt (fun z => P (coord z r y)) ((-r⁻¹) • fderiv ℝ P (coord x r y)) x := by
  have h₁ : HasFDerivAt (fun z => coord z r y)
      (r⁻¹ • (-ContinuousLinearMap.id ℝ E)) x :=
    ((hasFDerivAt_id x).const_sub y).const_smul r⁻¹
  have h₂ := (h.smooth.differentiable (by simp) (coord x r y)).hasFDerivAt.comp x h₁
  have eq : (fderiv ℝ P (coord x r y)).comp (r⁻¹ • (-ContinuousLinearMap.id ℝ E)) =
      (-r⁻¹) • fderiv ℝ P (coord x r y) := by
    ext z
    simp
  rw [eq] at h₂
  exact h₂

theorem Kernel.derivative (h : Kernel P) (hf : Integrable F μ) (r : ℝ) (x : E) :
    HasFDerivAt (wave μ P F r) ((-r⁻¹) • wave μ (fderiv ℝ P) F r x) x := by
  let D := fun z y => (-r⁻¹) • F y • fderiv ℝ P (coord z r y)
  obtain ⟨M,hM,hb⟩ := h.diff.bound
  have h₀ : Integrable (D x) μ :=
    (wave_int hf h.diff.smooth.continuous h.diff.compact x r).smul (-r⁻¹)
  have h₁ (y z : E) : ‖D z y‖ ≤ (‖-r⁻¹‖ * M) * ‖F y‖ := by
    rw [show D z y = _ from rfl,norm_smul,norm_smul]
    calc
      _ ≤ ‖-r⁻¹‖ * (‖F y‖ * M) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have hd (y z : E) : HasFDerivAt (fun w => F y • P (coord w r y)) (D z y) z := by
    unfold D
    rw [smul_comm]
    exact (center_deriv h z y r).const_smul (F y)
  have H : HasFDerivAt (fun z : E => ∫ y, F y • P (coord z r y) ∂μ)
      (∫ y, D x y ∂μ) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F':=D) univ_mem _
      (wave_int hf h.smooth.continuous h.compact x r) h₀.aestronglyMeasurable
      _ (hf.norm.const_mul (‖-r⁻¹‖ * M))
    · exact Eventually.of_forall fun y z _ => hd _ _
    · exact Eventually.of_forall fun z =>
        (wave_int hf h.smooth.continuous h.compact z r).aestronglyMeasurable
    · exact Eventually.of_forall fun y z _ => h₁ _ _
  unfold D at H
  rw [integral_smul] at H
  unfold wave
  rw [smul_comm]
  exact H.const_smul _

theorem Kernel.continuous (h : Kernel P) (hf : Integrable F μ) (r : ℝ) :
    Continuous (wave μ P F r) :=
  continuous_iff_continuousAt.mpr fun x => (h.derivative hf r x).continuousAt

theorem avg_continuous (hg : Integrable g μ) (r : ℝ) :
    Continuous (avg μ g r) := by
  have hb := weight_smooth.continuous.bounded_above_of_compact_support (weight_compact (E:=E))
  obtain ⟨M,hM⟩ := hb
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Tendsto.const_smul
  apply tendsto_integral_filter_of_dominated_convergence (fun y => M * ‖g y‖)
  · exact Eventually.of_forall fun z => (scale_int hg z r).aestronglyMeasurable
  · exact Eventually.of_forall fun z => Eventually.of_forall fun y => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  · exact hg.norm.const_mul _
  exact Eventually.of_forall fun y =>
    ((center_deriv weight_kernel x y r).continuousAt.tendsto.smul tendsto_const_nhds)

end NonLocalLib.Application.G8.Interior
