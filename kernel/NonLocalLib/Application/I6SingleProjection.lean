module
public import NonLocalLib.Application.I6SingleNormal
public import NonLocalLib.Application.I6DefectSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Reduction to a single auxiliary projection in the codimension-one case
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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form

open Hats Coordinates
variable (D : Form T B A) [CompleteSpace F] [NeZero d]

/-- A closed hyperplane of strong Laplace data gives a closed hyperplane
of strong data for any uniformly positive Lipschitz scalar diffusion. The
unit vector depends on the operator, not on the horizontal trial space. -/
theorem single_direction (ha : 1 ≤ A) (hs : D.scalarDiffusion)
    {p : Lp ℝ 2 (baseVol T)} (hp : p ≠ 0)
    (hl : ∀ x, x ∈ lapStrongData T ↔ ⟪x,p⟫ = 0) :
    (∃ K > (0:ℝ), D.graphEstimate K) ∧
    ∃ z ∈ D.loadsᗮ, ‖z‖ = 1 ∧
      ∀ U : Submodule ℝ F, ∀ [FiniteDimensional ℝ U],
        D.defect U = ‖Base.residual U (B.inc.adjoint z)‖ := by
  obtain ⟨R⟩ := D.transport ha hs
  obtain ⟨z,hz,hn,hspan⟩ := R.normal ha hp hl
  refine ⟨(D.lap_closed_iff ha hs).mpr ?_,z,hz,hn,fun U _ => D.one_direction U hz hn hspan⟩
  have he : lapStrongData T = {x | ⟪x,p⟫ = 0} := Set.ext hl
  rw [he]
  exact isClosed_eq (continuous_id.inner continuous_const) continuous_const

omit [NeZero d] in
theorem complete_grid (ht : D.completeTests) (U : Submodule ℝ F)
    [FiniteDimensional ℝ U] (κ : ℝ) (M : ℕ) :
    gridCost D U κ M = linearSize (costFactor A) C d N * κ := by
  rw [gridCost,D.complete_zero U ht,mul_zero,add_zero]

#print axioms single_direction
#print axioms complete_grid

end Form

end NonLocalLib.Application.I6.Graded.Fifth
