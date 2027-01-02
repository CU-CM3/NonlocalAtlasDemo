module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7CubicProfile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Bounds and the strict location of the maximizing radius
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

theorem phi_nonneg (r : ℝ) : 0 ≤ Φ r := pow_nonneg (le_max_left _ _) _

theorem phi_small {r : ℝ} (hr : r ≤ 2) : Φ r = (2-r)^3 := by
  rw [Φ,truncated,max_eq_right (sub_nonneg.mpr hr)]

theorem phi_large {r : ℝ} (hr : 2 ≤ r) : Φ r = 0 := by
  simp [Φ,truncated,max_eq_left (sub_nonpos.mpr hr)]

theorem phi_one {r : ℝ} (hr : r ≤ 1) : 1 ≤ Φ r := by
  rw [phi_small (by linarith : r ≤ 2)]
  exact one_le_pow₀ (by linarith : 1 ≤ 2-r)

theorem phi_bound {r : ℝ} (hr : 0 ≤ r) : Φ r ≤ 8 := by
  unfold Φ truncated
  exact (pow_le_pow_left₀ (le_max_left _ _)
    (max_le (by norm_num : (0:ℝ) ≤ 2) (sub_le_self 2 hr)) 3).trans (by norm_num)

theorem strict_peak (r : ℝ) (hr : r ∈ Icc (0:ℝ) 2) :
    r*Φ r + 1/2*(r-1/2)^2 ≤ 1/2*Φ (1/2) := by
  rw [phi_small hr.2,phi_small (by norm_num : (1:ℝ)/2 ≤ 2)]
  have hp : 0 ≤ r^2-5*r+25/4 := by nlinarith [sq_nonneg (r-5/2)]
  linarith only [mul_nonneg (sq_nonneg (r-1/2)) hp]

theorem profile : Profile Φ (1/2) := by
  refine ⟨smooth.continuous.continuousOn,fun r _ => phi_nonneg r,fun _ hr => phi_one hr.2.le,
    by norm_num,fun r hr => ?_⟩
  linarith [strict_peak r hr,sq_nonneg (r-1/2)]

theorem supported (s : ℝ) (hs : 2 ≤ s) : Φ s = 0 := phi_large hs

end NonLocalLib.Application.G7.Endpoint
