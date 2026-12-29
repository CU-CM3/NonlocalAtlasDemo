module
public import NonLocalLib.Application.I6Pairs
public import NonLocalLib.Application.I6GradedOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · transport physical minimizers to trace estimates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Slab
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}

open Mesh NonLocalLib.Kernel.Optimality
variable [CompleteSpace H] [CompleteSpace E] (D : Slab B E s Y)
  (V : Submodule ℝ E) [V.HasOrthogonalProjection]

/-- Transfer any reduced estimate to the original state-control pairs.
The state equations are kept as predicates, so the two admissible sets
can differ in the case of piecewise constant controls. -/
theorem pair_transfer {q g : H → E → Prop}
    (cq : ∀ r y, q r y ↔ y = D.J.adjoint r)
    (cg : ∀ r y, g r y ↔ y = extension D.J V r)
    {Z W : Set H} {u r w : H} {μ : ℝ} {y z : E}
    (first : Optimal q D.J Z u μ y r) (second : Optimal g D.J W u μ z w)
    (P : H → H → Prop)
    (estimate : r ∈ Z → w ∈ W → IsMinOn (NonLocalLib.Kernel.Optimality.cost (state D.J) u μ) Z r →
      IsMinOn (NonLocalLib.Kernel.Optimality.cost (discrete D.J V) u μ) W w →
      P (state D.J r) (discrete D.J V w)) :
    P (D.J y) (D.J z) := by
  obtain ⟨hr,hy,hm⟩ := (optimal_iff_reduced q D.J D.J.adjoint cq Z u μ y r).mp first
  obtain ⟨hw,hz,hn⟩ := (optimal_iff_reduced g D.J (extension D.J V) cg W u μ z w).mp second
  rw [hy,hz]
  exact estimate hr hw hm hn

#print axioms pair_transfer

end NonLocalLib.Application.I6.Graded.Slab
