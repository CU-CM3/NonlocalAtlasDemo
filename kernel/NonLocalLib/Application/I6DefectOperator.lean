module
public import NonLocalLib.Application.I6MatrixEquivalence
public import NonLocalLib.Application.I6FifthState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · The orthogonal complement left by (3.3) and its Galerkin error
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

variable (D : Form T B A) [CompleteSpace F]

theorem split_load (he : Elliptic D) (x : Lp ℝ 2 (baseVol T)) :
    ∃ y ∈ D.loads, ∃ z ∈ D.loadsᗮ, x = y+z ∧ ‖x‖^2 = ‖y‖^2 + ‖z‖^2 := by
  let _ : CompleteSpace D.loads := completeSpace_coe_iff_isComplete.mpr (D.loads_closed he).isComplete
  let y := D.loads.starProjection x
  have hy : y ∈ D.loads := D.loads.starProjection_apply_mem x
  have hz : x-y ∈ D.loadsᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hn : ⟪y,x-y⟫ = 0 := hz y hy
  have h : x = y + (x-y) := (add_sub_cancel _ _).symm
  refine ⟨y,hy,x-y,hz,h,?_⟩
  have ht := norm_add_sq_real y (x-y)
  rwa [← h,hn,mul_zero,add_zero] at ht

/-- The image of the exceptional L² data under the weak solution operator. -/
def exceptional : Submodule ℝ F := D.loadsᗮ.map B.inc.adjoint.toLinearMap

variable (U : Submodule ℝ F) [U.HasOrthogonalProjection]

/-- Energy projection error restricted to the missing loads. -/
def defectOperator : D.loadsᗮ →L[ℝ] F :=
  (Base.residual U).comp (B.inc.adjoint.comp D.loadsᗮ.subtypeL)

def defect := ‖D.defectOperator U‖

theorem defect_nn : 0 ≤ D.defect U := norm_nonneg (D.defectOperator U)

theorem defect_lower {K : ℝ} (hr : B.Ritz U K) : D.defect U ≤ K :=
  (D.defectOperator U).opNorm_le_bound hr.1 (fun z => hr.strong z.val)

theorem defect_upper {z : Lp ℝ 2 (baseVol T)} (hz : z ∈ D.loadsᗮ) :
    ‖Base.residual U (B.inc.adjoint z)‖ ≤ D.defect U * ‖z‖ :=
  (D.defectOperator U).le_opNorm ⟨z,hz⟩

theorem zero_defect : D.defect U = 0 ↔ D.exceptional ≤ U := by
  constructor
  · intro h x hx
    obtain ⟨z,hz,rfl⟩ := hx
    have ht := D.defect_upper U hz
    rw [h,zero_mul] at ht
    have hu := norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))
    apply Submodule.starProjection_eq_self_iff.mp
    exact (sub_eq_zero.mp hu).symm
  intro h
  apply le_antisymm _ (D.defect_nn U)
  apply (D.defectOperator U).opNorm_le_bound le_rfl
  intro z
  have he : U.starProjection (B.inc.adjoint z.val) = B.inc.adjoint z.val :=
    Submodule.starProjection_eq_self_iff.mpr (h ⟨z.val,z.property,rfl⟩)
  change ‖B.inc.adjoint z.val - U.starProjection (B.inc.adjoint z.val)‖ ≤ _
  rw [he,sub_self,norm_zero,zero_mul]

#print axioms split_load
#print axioms defect_nn
#print axioms defect_lower
#print axioms defect_upper
#print axioms zero_defect

end Form

end NonLocalLib.Application.I6.Graded.Fifth
