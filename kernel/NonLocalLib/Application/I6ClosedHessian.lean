module
public import NonLocalLib.Application.I6GraphHessian
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · The Hessian as a closed operator on the attainable loads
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

theorem hessian_selection :
    ∃ L : D.loads →ₗ[ℝ] MatrixSpace T, ∀ x : D.loads,
      (D.pair (B.inc.adjoint x.val), L x) ∈ secondGraph T := by
  have H (x : D.loads) : ∃ q, (D.pair (B.inc.adjoint x.val),q) ∈ secondGraph T := x.property
  choose L hL using H
  let P : D.loads →ₗ[ℝ] MatrixSpace T := {
    toFun := L
    map_add' := by
      intro x y
      apply unique_hessian (hL (x+y))
      simp only [Submodule.coe_add,pair,map_add]
      exact (secondGraph T).add_mem (hL x) (hL y)
    map_smul' := by
      intro r x
      apply unique_hessian (hL (r • x))
      simp only [Submodule.coe_smul,pair,map_smul,RingHom.id_apply]
      exact (secondGraph T).smul_mem r (hL x) }
  exact ⟨P,hL⟩

/-- Completeness is required only of the subspace of attainable data.
The Hessian is obtained by uniqueness of mixed distributional derivatives. -/
theorem continuous_hessian (hc : IsClosed (D.loads : Set (Lp ℝ 2 (baseVol T)))) :
    ∃ L : D.loads →L[ℝ] MatrixSpace T, ∀ x : D.loads,
      (D.pair (B.inc.adjoint x.val), L x) ∈ secondGraph T := by
  let _ : CompleteSpace D.loads := completeSpace_coe_iff_isComplete.mpr hc.isComplete
  obtain ⟨L,hL⟩ := D.hessian_selection
  have h : Continuous L := by
    apply L.continuous_of_seq_closed_graph
    intro u x y hu hv
    have ht := D.cont_pair.comp (B.inc.adjoint.continuous.comp D.loads.subtypeL.continuous)
    have h₁ := (ht.tendsto x).comp hu
    apply unique_hessian _ (hL x)
    exact (smoothGraph T).isClosed_topologicalClosure.mem_of_tendsto
      (h₁.prodMk_nhds hv) (Eventually.of_forall fun n => hL (u n))
  exact ⟨⟨L,h⟩,hL⟩

#print axioms hessian_selection
#print axioms continuous_hessian

end Form

end NonLocalLib.Application.I6.Graded.Fifth
