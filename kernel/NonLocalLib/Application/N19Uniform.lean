module

public import NonLocalLib.Kernel.ExtensionLayer
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N19 · The vertical contribution on quasi-uniform patches
-/

public section

open MeasureTheory Set NonLocalLib.Kernel.Extension

namespace NonLocalLib.Application.N19Uniform

variable {s m h : ℝ}

private theorem outer (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hh : 0 < h) (f : ℝ) :
    IntegrableOn (vertical s (1 - 2 * s) m f) (Ioi h) ∧
    ‖h ^ 2 * ∫ y in Ioi h, vertical s (1 - 2 * s) m f y‖ ≤
      (verticalConstant s ^ 2 / (2 - 2 * s) * h ^ (2 * s)) * f ^ 2 := by
  have small : 2 * s - 2 - 1 < -1 := by linarith only [hs.2]
  have i := (integrableOn_Ioi_rpow_of_lt small hh).integrable.const_mul
    (verticalConstant s ^ 2 * f ^ 2)
  have meas : Measurable (vertical s (1 - 2 * s) m f) := by
    have d := measurable_deriv (deriv (mode s m))
    unfold vertical
    fun_prop
  have bound : ∀ᵐ y ∂volume.restrict (Ioi h),
      ‖vertical s (1 - 2 * s) m f y‖ ≤
      (verticalConstant s ^ 2 * f ^ 2) * y ^ (2 * s - 2 - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact vertical_bound hs hm (hh.trans hy) (by ring) f
  refine ⟨i.mono' meas.aestronglyMeasurable bound, ?_⟩
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le i bound)
    (sq_nonneg h)).trans_eq
  rw [integral_const_mul, integral_Ioi_rpow_of_lt small hh, sub_add_cancel]
  have eq : h ^ (2 * s) = h ^ (2 * s - 2) * h ^ 2 := by
    rw [← Real.rpow_two h, ← Real.rpow_add hh, sub_add_cancel]
  rw [eq, show 2 - 2 * s = -(2 * s - 2) by ring, div_neg]
  ring

-- claim: N19-t5-1@2
/-- Theorem 5.1, p. 34, vertical part of (5.2). On every patch above
height h, use the explicit mode estimate for the second derivative.
Summing the weighted integrals from h to infinity, including the mesh
factor h², gives a bound of order h^(2s) for this contribution.
This uses a square-summable source and spectral coordinates. It does
not include the first two layers, horizontal errors, interpolation
stability or the truncation argument in (5.5). -/
theorem outerPatches (hs : s ∈ Ioo (0 : ℝ) 1) (hh : 0 < h)
    {e f : ℕ → ℝ} (he : ∀ n, 0 < e n) (hf : Summable (fun n => f n ^ 2)) :
    let cost := fun n => h ^ 2 * ∫ y in Ioi h, vertical s (1 - 2 * s) (e n) (f n) y
    (∀ n, IntegrableOn (vertical s (1 - 2 * s) (e n) (f n)) (Ioi h)) ∧
    Summable cost ∧
    (∑' n, cost n) ≤ (verticalConstant s ^ 2 / (2 - 2 * s) * h ^ (2 * s)) *
      ∑' n, f n ^ 2 := by
  have major := hf.mul_left (verticalConstant s ^ 2 / (2 - 2 * s) * h ^ (2 * s))
  have bd (n : ℕ) := (outer hs (he n) hh (f n)).2
  have summable := Summable.of_norm_bounded major bd
  refine ⟨fun n => (outer hs (he n) hh (f n)).1, summable, ?_⟩
  rw [← tsum_mul_left]
  exact summable.tsum_le_tsum (fun n => (le_abs_self _).trans (bd n)) major

#print axioms outerPatches

end NonLocalLib.Application.N19Uniform
