module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7CubicData
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · The coefficient used on p. 34 is strictly positive
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

def moment4 := ∫ t : ℝ, (Φ |t|)^4 * |t|^4

theorem positive_moment : 0 < moment4 := by
  let f := fun t : ℝ => (Φ |t|)^4 * |t|^4
  have hc : Continuous f := ((smooth.continuous.comp continuous_abs).pow 4).mul
    (continuous_abs.pow 4)
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ) 2)
    intro t ht
    have he : 2 ≤ |t| := by
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at ht
      exact le_of_not_ge ht
    simp [f,phi_large he]
  have h1 : f 1 ≠ 0 := by
    norm_num [f,phi_small (show (1:ℝ) ≤ 2 by norm_num)]
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs
    (fun t => by change 0 ≤ (Φ |t|)^4 * |t|^4; positivity) h1

end NonLocalLib.Application.G7.Endpoint
