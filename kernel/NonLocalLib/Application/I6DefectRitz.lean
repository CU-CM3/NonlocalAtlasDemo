module
public import NonLocalLib.Application.I6RegularResidual
public import NonLocalLib.Application.I6DefectOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · An explicit two-sided estimate for the horizontal Ritz constant

There is no assumption of strong solvability and no extra coefficient restriction here.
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
namespace Hats

open Coordinates
variable [Fintype σ] [CompleteSpace F] {D : Form T B A} (L : Hats D)
    {U : Submodule ℝ F} [U.HasOrthogonalProjection]

theorem split_residual (P : Fifth.Physical T A ρ) (hh : h ≤ A)
    (hp : BoundaryPicks T) (he : Elliptic D) (hs : L.trial ≤ U)
    {y z : Lp ℝ 2 (baseVol T)} (hy : y ∈ D.loads) (hz : z ∈ D.loadsᗮ) :
    ‖Base.residual U (B.inc.adjoint (y+z))‖ ≤
      linearSize (costFactor A) C d N * h * ‖y‖ + D.defect U * ‖z‖ := by
  rw [map_add,map_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((L.residual_mono hs _).trans (L.regular_residual P hh hp he hy)) (D.defect_upper U hz))

/-- The only unpriced component is the projection error on the exceptional
subspace, measured on L² data. No mesh-independent size is asserted. -/
def ritzCost (D : Form T B A) (U : Submodule ℝ F) [U.HasOrthogonalProjection] :=
  Real.sqrt ((linearSize (costFactor A) C d N*h)^2+(D.defect U)^2)

-- claim: I6-t5-3@1
/-- Under the displayed regularity estimate, the Ritz constant is bounded
below by the defect and above by its Euclidean combination with the
regular O(h) term. Apply with U equal to the original nodal space. -/
theorem defect_ritz (P : Fifth.Physical T A ρ) (hh : h ≤ A)
    (hp : BoundaryPicks T) (he : Elliptic D) (hs : L.trial ≤ U) :
    B.Ritz U (ritzCost D U) ∧ ∀ K, B.Ritz U K → D.defect U ≤ K := by
  refine ⟨⟨Real.sqrt_nonneg _,fun x => ⟨_,U.starProjection_apply_mem (B.inc.adjoint x),?_⟩⟩,
    fun _ => D.defect_lower U⟩
  let a := linearSize (costFactor A) C d N * h
  let b := D.defect U
  obtain ⟨y,hy,z,hz,hx,hn⟩ := D.split_load he x
  have ht : ‖Base.residual U (B.inc.adjoint x)‖ ≤ a*‖y‖ + b*‖z‖ := by
    rw [hx]; exact L.split_residual P hh hp he hs hy hz
  apply ht.trans
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  change _ ≤ (Real.sqrt (a^2+b^2)*‖x‖)^2
  rw [mul_pow,Real.sq_sqrt (by positivity),hn]
  linarith only [sq_nonneg (a*‖z‖ - b*‖y‖)]

#print axioms split_residual
#print axioms defect_ritz

end Hats

end NonLocalLib.Application.I6.Graded.Fifth
