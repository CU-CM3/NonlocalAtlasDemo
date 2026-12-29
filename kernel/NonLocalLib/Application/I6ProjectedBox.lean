module
public import NonLocalLib.Application.I6ProjectedControl
public import NonLocalLib.Application.I6GradedVariationalBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · variable control bounds and the projected argument
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Mesh
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable {X F E G Tr : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    [AddCommGroup Tr] [Module ℝ Tr] [Lattice Tr]
    {B : Base (Lp ℝ 2 ν) F} {s Y γ L R : ℝ} {M : ℕ}
    {D : Slab B E s Y} {U : Submodule ℝ F} [FiniteDimensional ℝ U]
    {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    (grid : Mesh D U V γ M L) (O : LatticeData B G Tr)
    {lo hi : G} {μ : ℝ} {z w u : Lp ℝ 2 ν}

include grid in
theorem projected_box {k N Q : ℝ} {n : ℕ} (hk : 0 < k)
    (iv : B.Inverse (U.map B.inc.toLinearMap) (k*M)) (hN : 0 < N)
    (hq : 0 ≤ Q) (count : N ≤ (Q*M)^(n+1))
    (hab : ∀ᵐ x ∂ν, O.val lo x ≤ O.val hi x) (hm : 0 < μ)
    (sign : s ≤ 1/2 → O.trace lo ≤ 0 ∧ 0 ≤ O.trace hi)
    (hu : B.sob (1-s) u R) (hz : z ∈ boxOf ν (O.val lo) (O.val hi))
    (hw : w ∈ boxOf ν (O.val lo) (O.val hi))
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state D.J) u μ)
      (boxOf ν (O.val lo) (O.val hi)) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost (discrete D.J V) u μ)
      (boxOf ν (O.val lo) (O.val hi)) w) :
    let P := projectionFactor s γ L B.c k Q * countRate Y (2*s) (1+s) N n *
      (B.size (1-s) z + B.size (1-s) u)
    let C := controlFactor s (B.embed s) μ B
    ‖z-w‖ ≤ C * P ∧
      ‖discrete D.J V w - state D.J z‖ ≤ ((B.embed s)^2 * C + 1) * P := by
  have hc := boxOf_closed ν (O.val lo) (O.val hi)
  have hv := boxOf_convex ν (O.val lo) (O.val hi)
  have hs := (minimum_iff _ _ _ hc hv hm hz).mp first
  have hd := (minimum_iff _ _ _ hc hv hm hw).mp second
  have hr := O.admissible_order (D := D) hab hm sign hu hz hs
  exact grid.projected_variational hk le_rfl iv hN hq count hm hz hw hs hd hr hu.exact_norm.1

#print axioms projected_box

end NonLocalLib.Application.I6.Graded.Mesh
