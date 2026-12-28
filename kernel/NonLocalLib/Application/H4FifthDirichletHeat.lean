module

public import NonLocalLib.Application.H4FifthSpectralGraph
public import NonLocalLib.Application.H4FifthBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Reading the Dirichlet graph on the actual spatial Hilbert space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Unique
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {B : HilbertBasis ℕ ℝ E} {T : ℝ → E →L[ℝ] E} {x y : E}

/-- The ordinary symmetric heat action with the Dirichlet eigenmodes
from (2.4). No generator-domain formula is included. -/
structure Dirichlet (T : ℝ → E →L[ℝ] E) (B : HilbertBasis ℕ ℝ E)
    (μ : ℕ → ℝ) : Prop where
  action : Action T
  symmetric : ∀ r ≥ 0, ∀ x y, ⟪x, T r y⟫ = ⟪T r x, y⟫
  eigen : ∀ r ≥ 0, ∀ n, T r (B n) = exp (-μ n*r) • B n

namespace Dirichlet

variable (k : Dirichlet T B μ)
include k

omit [CompleteSpace E] in
theorem diagonal : Diagonal T μ (fun n => innerSL ℝ (B n)) := by
  refine ⟨k.action,?_,?_⟩
  · intro x y he
    apply B.repr.injective
    apply lp.ext
    funext n
    rw [B.repr_apply_apply,B.repr_apply_apply]
    exact he n
  intro r hr n x
  change ⟪B n,T r x⟫ = exp (-μ n*r) * ⟪B n,x⟫
  rw [k.symmetric r hr,k.eigen r hr,real_inner_smul_left]

-- claim: H4-t3-6@1
/-- On the spatial Hilbert space the coefficient relations are
equivalent to the actual strong right derivative of the heat orbit. -/
theorem strong : graph T x y ↔ ∀ n, ⟪B n,y⟫ = -μ n * ⟪B n,x⟫ :=
  k.diagonal.domain

#print axioms strong

end Dirichlet
end Unique

end NonLocalLib.Application.H4.Fifth
