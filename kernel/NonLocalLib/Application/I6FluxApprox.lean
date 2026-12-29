module
public import NonLocalLib.Application.I6FluxBracket
public import NonLocalLib.Application.I6ChamberMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Allowing an approximate representative for a single missing direction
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

variable [CompleteSpace F] {D : Form T B A}
variable (U : Submodule ℝ F) [U.HasOrthogonalProjection]

theorem probe_approx {z y : Lp ℝ 2 (baseVol T)} (hz : z ∈ D.loadsᗮ)
    (hn : ‖z‖ = 1) {η : ℝ} (hy : ‖y-z‖ ≤ η) {v : F} (hv : v ∈ Uᗮ) :
    |⟪y,B.inc v⟫| - η * ‖B.inc v‖ ≤ D.defect U * ‖v‖ := by
  have h := probe_lower U hz hv
  rw [hn,mul_one] at h
  have hu := (abs_real_inner_le_norm (y-z) (B.inc v)).trans
    (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  apply sub_le_iff_le_add.mpr
  have ht := (abs_add_le _ _).trans (add_le_add h hu)
  rwa [← inner_add_left,add_sub_cancel] at ht

/-- The data perturbation is charged once, independently of the mesh.
An approximate flux must have the stated distributional divergence. -/
theorem approx_flux (hm : D.regularMatrix) {z y g : Lp ℝ 2 (baseVol T)}
    {η : ℝ} (hy : ‖y-z‖ ≤ η)
    {q : Lp (Plane d) 2 (baseVol T)} (hq : D.fluxLoad q g)
    {w : F} (hw : w ∈ U) :
    ‖Base.residual U (B.inc.adjoint z)‖ ≤
      (η + ‖y - D.pot (B.inc w) - g‖)*‖B.inc‖ + ‖q - D.act w‖*‖D.grad‖ := by
  apply (flux_upper U hm hq hw).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [show z - D.pot (B.inc w) - g = (z-y) + (y - D.pot (B.inc w) - g) by abel]
  apply (norm_add_le _ _).trans
  rw [norm_sub_rev z y]
  exact add_le_add_left hy _

-- claim: I6-t5-3@1
/-- For a hyperplane of strong Laplace data a single pair of bounds
works for every trial space. The assumption on Laplace data is explicit.
The auxiliary vector z is fixed before choosing any discretization. -/
theorem bracket [NeZero d] (ha : 1 ≤ A) (hs : D.scalarDiffusion) (hm : D.regularMatrix)
    {p : Lp ℝ 2 (baseVol T)} (hp : p ≠ 0)
    (hl : ∀ x, x ∈ lapStrongData T ↔ ⟪x,p⟫ = 0) :
    ∃ z ∈ D.loadsᗮ, ‖z‖ = 1 ∧
      ∀ V : Submodule ℝ F, ∀ [FiniteDimensional ℝ V],
      ∀ y η, ‖y-z‖ ≤ η → ∀ v ∈ Vᗮ, ∀ w ∈ V,
      ∀ q g, D.fluxLoad q g →
      |⟪y,B.inc v⟫| - η*‖B.inc v‖ ≤ D.defect V * ‖v‖ ∧
      D.defect V ≤ (η + ‖y - D.pot (B.inc w) - g‖)*‖B.inc‖ + ‖q - D.act w‖*‖D.grad‖ := by
  obtain ⟨_,z,hz,hn,he⟩ := D.single_direction ha hs hp hl
  refine ⟨z,hz,hn,fun V _ y η hy _ hv _ hw _ _ hq => ⟨probe_approx V hz hn hy hv,?_⟩⟩
  rw [he V]
  exact approx_flux V hm hy hq hw

#print axioms probe_approx
#print axioms approx_flux
#print axioms bracket

end Form

end NonLocalLib.Application.I6.Graded.Fifth
