module

public import NonLocalLib.Application.I6FifthHatSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact identification of the horizontal Galerkin trial space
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


omit [Fintype σ] in
theorem pointwise {f : Plane d → ℝ} (hp : R.polynomial f) (i : ι)
    {x : Plane d} (hx : x ∈ piece R.board i) :
    ((R.board.S i).assemble (fun j => f (R.board.vertex j)) x).1 = f x := by
  obtain ⟨r,g,he⟩ := hp i
  rw [he hx]
  change ((R.S i).shape.assemble (fun j => f (R.vertex j)) x).1 = _
  rw [Shape.assemble,Prod.fst_sum]
  apply Eq.trans _ ((R.S i).interpolate r g hx)
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [he (R.vertex_mem i hj)]
  rfl

theorem onto : R.space ≤ L.trial.map B.inc.toLinearMap := by
  rintro x ⟨f,_,hb,hp,hx⟩
  let a := fun j => f (R.board.vertex j)
  have ha : ∀ j, R.board.boundary j → a j = 0 :=
    fun j hj => hb _ (R.boundary_vertices j hj)
  refine ⟨L.nodal a,L.conforming a,Lp.ext ?_⟩
  change ∀ᵐ y ∂baseVol R.board, B.inc (L.nodal a) y = x y
  refine R.assemble_ae (fun i => ?_)
  filter_upwards [L.shape_array i a ha,on_piece hx i,
    ae_restrict_mem (compact_piece R.board i).measurableSet] with y he hy hm
  exact (congrArg Prod.fst he).trans ((R.pointwise hp i hm).trans hy.symm)

-- claim: I6-t5-3@1
/-- Equality in both directions with the continuous piecewise P₁
space of (5.5) on the base, with the Dirichlet boundary condition. -/
theorem trial_exact : L.trial.map B.inc.toLinearMap = R.space :=
  le_antisymm (R.trial_in L) (R.onto L)

#print axioms trial_exact

end SimplexGrid

end NonLocalLib.Application.I6.Graded.Fifth
