module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.MetricSpace.Contracting
public import NonLocalLib.Kernel.MintyStepStair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniform defect of the integrated equation
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MintyStep

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {F : X → X} {K : ℝ} {S : Set X} {x y : X}

variable {q : ℕ → X} {n : ℕ} {a b h T : ℝ}

theorem Sequence.endpoints (he : Sequence F h q) (hh : 0 < h) (hb : ∀ n, ‖q n‖ ≤ K)
    (n : ℕ) : F (q n) + (∫ t in (0:ℝ)..(n:ℝ)*h, stair h q t) = F (q 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [← intervalIntegral.integral_add_adjacent_intervals (stair_int hb h 0 (n*h))
      (stair_int hb h (n*h) ((n+1)*h)),partial_cell hh q (by linarith) le_rfl,
      show ((n:ℝ)+1)*h - n*h = h by ring,← ih,← he n]
    abel

theorem Sequence.defect (he : Sequence F h q) (hh : 0 < h) (hb : ∀ n, ‖q n‖ ≤ K)
    (ht : 0 ≤ b) :
    ‖F (stair h q b) + (∫ t in (0:ℝ)..b, stair h q t) - F (q 0)‖ ≤ h*K := by
  let n := ⌊b/h⌋₊
  have hl : (n:ℝ)*h ≤ b := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le))
  have hu : b ≤ ((n:ℝ)+1)*h := ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (b/h))).le
  change ‖F (q (n+1)) + _ - _‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (stair_int hb h 0 (n*h))
    (stair_int hb h (n*h) b),partial_cell hh q hl hu,← he.endpoints hh hb n,← he n]
  have hEq (x y z : X) : x+(y+(b-n*h) • z)-(x+h • z+y) = -(((n:ℝ)+1)*h-b) • z := by
    rw [show -(((n:ℝ)+1)*h-b) = (b-n*h)-h by ring,sub_smul (b-n*h) h z]
    abel
  rw [hEq,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sub_nonneg.mpr hu)]
  exact mul_le_mul (by linarith) (hb _) (norm_nonneg _) hh.le

end NonLocalLib.Kernel.MintyStep
