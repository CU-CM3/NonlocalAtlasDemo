module

public import NonLocalLib.Application.E8BoundaryQuadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One bound for all points of a finite dyadic grid
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

variable {q : ℝ} {i j : ℕ}

theorem point_bound (hq : 0 < q) (v : X) (f : X → ℝ) (x : X) (hi : i < 2^k) :
    f (point v k i x)^2 ≤ mass q k * gridEnergy v f q k x := by
  induction k generalizing i with
  | zero =>
    have he : i = 0 := by simpa using hi
    simp [he,point_zero,mass,gridEnergy]
  | succ k ih =>
    have hj : i/2 < 2^k := by rw [pow_succ] at hi;omega
    have hp := ih hj
    rw [show mass q (k+1) = mass q k + q^k by rw [mass,mass,Finset.sum_range_succ,add_assoc],
      show gridEnergy v f q (k+1) x = gridEnergy v f q k x + level v f q k x by
        rw [gridEnergy,gridEnergy,Finset.sum_range_succ,add_assoc]]
    have he : i = 2*(i/2) ∨ i = 2*(i/2)+1 := by omega
    rcases he with he|he
    · conv_lhs => rw [he,point_even]
      refine hp.trans ?_
      exact mul_le_mul (le_add_of_nonneg_right (pow_pos hq k).le)
        (le_add_of_nonneg_right (level_nn hq _ _ _ _)) (gridEnergy_nn hq _ _ _ _)
        (add_pos (mass_pos hq k) (pow_pos hq k)).le
    · have h := weighted (mass_pos hq k) (pow_pos hq k) hp (node_sq hq v f x hj)
      rw [nodes,inc,add_sub_cancel] at h
      conv_lhs => rw [he,point_succ,point_even]
      exact h

end NonLocalLib.Application.E8.Boundary
