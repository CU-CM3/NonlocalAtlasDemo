module

public import NonLocalLib.Application.I6FifthTraceSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identification of (5.7) on a simplicial base
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
open scoped Classical
namespace SimplexGrid
variable (R : SimplexGrid d h C N ι σ)
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol R.board)) F} [Fintype σ]
    {D : Form R.board B A} (L : Hats D)
open Mesh Coordinates Cylinder
variable [CompleteSpace F] {s Y γ : ℝ} {M : ℕ}

-- claim: I6-t5-3@1
/-- The bottom trace of the discrete extension space is exactly the
continuous, zero-boundary, piecewise affine space on the base mesh. -/
theorem trace_exact (S : Scale s Y) (hi : Function.Injective B.inc)
    (grade : 3 ≤ γ*(2*s)) (layers : 0 < M) :
    (gridSpace B S hi γ M L.trial).map (cylinder B S hi).J.toLinearMap = R.space :=
  (product_trace (cylinder B S hi)
    (zero_lt_one.trans (grade_lower S.order grade)) layers _).trans (R.trial_exact L)

#print axioms trace_exact

end SimplexGrid

end NonLocalLib.Application.I6.Graded.Fifth
