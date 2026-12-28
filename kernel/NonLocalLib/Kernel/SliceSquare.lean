module

public import NonLocalLib.Kernel.SliceDiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Square error, L² convergence and the common L∞ bound -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ}

variable {V : Type*} [NormedAddCommGroup V]

def quadratic (μ : Measure ι) (w : ι → V) := ∫⁻ x, ‖w x‖ₑ ^ (2 : ℕ) ∂μ

theorem quadratic_root {w : ι → V} (hw : AEStronglyMeasurable w μ) :
    eLpNorm w 2 μ = quadratic μ w ^ (1/(2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hw,quadratic]
  norm_num

theorem quadratic_lim {w : ℕ → ι → V} (hw : ∀ n, AEStronglyMeasurable (w n) μ)
    (h : Tendsto (fun n => quadratic μ (w n)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (w n) 2 μ) atTop (𝓝 0) := by
  simp_rw [fun n => quadratic_root (hw n)]
  simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<1/2)]
    using (ENNReal.continuous_rpow_const (y := 1/(2:ℝ))).continuousAt.tendsto.comp h

theorem quadratic_from_norm {w : ℕ → ι → V} (hw : ∀ n, AEStronglyMeasurable (w n) μ)
    (h : Tendsto (fun n => eLpNorm (w n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => quadratic μ (w n)) atTop (𝓝 0) := by
  have he (n : ℕ) : eLpNorm (w n) 2 μ ^ (2:ℝ) = quadratic μ (w n) := by
    rw [quadratic_root (hw n),← ENNReal.rpow_mul]
    norm_num
  simpa only [Function.comp_def,he,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<2)]
    using (ENNReal.continuous_rpow_const (y := (2:ℝ))).continuousAt.tendsto.comp h

theorem section_bound (hu : Measurable u) (hw : ∀ x ∈ D, |u x| ≤ M)
    (ho : IsOpen D) :
    eLpNorm u ∞ (volume.restrict D) ≤ ENNReal.ofReal M := by
  rw [eLpNorm_exponent_top hu.aestronglyMeasurable,eLpNormEssSup_eq_essSup_eNorm]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hw x hx)

#print axioms quadratic_root
#print axioms quadratic_lim
#print axioms quadratic_from_norm
#print axioms section_bound
end NonLocalLib.Kernel.SliceLimit
