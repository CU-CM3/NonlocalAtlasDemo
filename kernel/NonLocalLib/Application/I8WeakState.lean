module

public import NonLocalLib.Application.I8
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# I8 · Weak lower semicontinuity before reducing the exterior control

The Dirichlet state map is a bounded linear map from exterior to
interior L². We use the weak topology on the state space and derive
the lower semicontinuity needed in the direct method on controls.
-/

public section

namespace NonLocalLib.Application.I8

open MeasureTheory
open scoped RealInnerProductSpace

section WeakContinuity

variable {Z H : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The state map in Riesz coordinates, tested against each state functional. -/
theorem state_weak_continuous (S : Z →L[ℝ] H) :
    Continuous (fun w : WeakDual ℝ Z =>
      toWeakSpace ℝ H (S ((InnerProductSpace.toDual ℝ Z).symm w.toStrongDual))) := by
  apply WeakSpace.continuous_of_continuous_eval
  intro f
  let x := (InnerProductSpace.toDual ℝ Z).symm (f.comp S)
  have pairing (w : WeakDual ℝ Z) :
      f (S ((InnerProductSpace.toDual ℝ Z).symm w.toStrongDual)) = w x := by
    change (f.comp S) ((InnerProductSpace.toDual ℝ Z).symm w.toStrongDual) =
      w.toStrongDual x
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_comm,
      InnerProductSpace.toDual_symm_apply]
  simp only [WeakSpace.pairing_apply_toWeakSpace_apply, pairing]
  exact WeakDual.continuous_eval (continuous_id : Continuous (id : WeakDual ℝ Z → WeakDual ℝ Z)) x

end WeakContinuity

section Exterior

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {Ω : Set X}

local notation "Z" => Lp ℝ 2 (ν.restrict Ωᶜ)
local notation "H" => Lp ℝ 2 (ν.restrict Ω)

-- claim: I8-result-3@1
/-- Theorem 4.1, printed p. 14, reduced problem (4.1). Given the bounded
Dirichlet state map and a weakly lower semicontinuous cost on interior
L², a nonempty closed convex set of exterior controls admits a minimizer
under either size condition. Uniqueness here is the listed branch with
convex state cost and strictly positive penalty. No assertion of uniqueness
with zero penalty is needed. -/
theorem dirichletMinimum (S : Z →L[ℝ] H) (J : H → ℝ)
    {K : Set Z} (ne : K.Nonempty) (closed : IsClosed K) (cv : Convex ℝ K)
    (lsc : LowerSemicontinuous (fun u : WeakSpace ℝ H => J ((toWeakSpace ℝ H).symm u)))
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (size : Bornology.IsBounded K ∨ (0 < ξ ∧ ∀ x, 0 ≤ J x)) :
    let F := fun z => J (S z) + ξ / 2 * ‖z‖ ^ 2
    (∃ z ∈ K, IsMinOn F K z) ∧
    (0 < ξ → ConvexOn ℝ Set.univ J → ∃! z, z ∈ K ∧ IsMinOn F K z) := by
  apply reducedMinimum S J ne closed cv _ hξ (size.imp_left isBounded_iff_forall_norm_le.mp)
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    lsc.comp (state_weak_continuous S)

#print axioms dirichletMinimum

end Exterior
end NonLocalLib.Application.I8
