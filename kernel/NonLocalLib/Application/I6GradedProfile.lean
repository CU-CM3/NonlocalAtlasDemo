module

public import NonLocalLib.Kernel.ExtensionLayer
public import NonLocalLib.Kernel.Grading
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cylinder modes, including their lower boundary values
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}


theorem positive_mode (hs : 0 < s) (hm : 0 < m) (y : ℝ) : 0 < mode s m y := by
  have hi : IntegrableOn (kernel s (m*y^2/4)) (Ioi 0) volume := by
    exact kernel_integrable hs (by positivity)
  apply div_pos _ (Real.Gamma_pos_of_pos hs)
  have h (t : ℝ) (ht : 0 < t) : 0 < kernel s (m*y^2/4) t :=
    mul_pos (weight_pos s ht) (Real.exp_pos _)
  apply (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (h t ht).le) hi).mpr
  apply lt_of_lt_of_le _ (measure_mono (show Ioi (0:ℝ) ⊆ Function.support _ from
    fun t ht => (h t ht).ne'))
  simp

theorem continuous_mode (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) :
    ContinuousOn (mode s m) (Ici 0) := by
  intro y hy
  rcases (mem_Ici.mp hy).eq_or_lt with rfl|h
  · have h := mode_zero hs.1 hm
    rw [← mode_value hs.1 m] at h
    exact continuousWithinAt_Ioi_iff_Ici.mp h
  exact (mode_deriv hs hm h).continuousAt.continuousWithinAt

theorem mode_slope (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    HasDerivAt (mode s m) (-(y ^ (2*s-1) * boundary s m y)) y := by
  have h := (mode_deriv hs hm hy).differentiableAt.hasDerivAt
  rw [boundary,← flux_formula hs hm hy,flux,mul_neg,neg_neg,← mul_assoc,← Real.rpow_add hy,
    show 2*s-1 + (1-2*s) = 0 by ring,Real.rpow_zero,one_mul]
  exact h

theorem boundary_pos (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (y : ℝ) :
    0 < boundary s m y := mul_pos
      (mul_pos (constant_pos hs) (Real.rpow_pos_of_pos hm s))
      (positive_mode (complement hs).1 hm y)

theorem boundary_cont (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) :
    ContinuousOn (boundary s m) (Ici 0) :=
  continuousOn_const.mul (continuous_mode (complement hs) hm)

def free (s m y : ℝ) := mode s m y / m ^ s

theorem free_slope (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    HasDerivAt (free s m) (-(y^(2*s-1) * (constant s * mode (1-s) m y))) y := by
  unfold free
  convert (mode_slope hs hm hy).div_const (m^s) using 1
  unfold boundary
  field_simp

theorem free_flux (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    HasDerivAt (fun x => constant s * mode (1-s) m x)
      (-(m * y ^ (1-2*s) * free s m y)) y := by
  have h := (boundary_deriv hs hm hy).div_const (m^s)
  have he : (fun x => boundary s m x / m^s) = fun x => constant s * mode (1-s) m x := by
    funext x
    unfold boundary
    field_simp
  rw [he] at h
  convert h using 1
  unfold free
  ring

end NonLocalLib.Application.I6.Graded
