module

public import NonLocalLib.Application.I6FifthSimplexGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global compatibility of simplicial nodal functions from face incidence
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



theorem agreement (i k : ι) (j : σ) (x : Plane d)
    (hi : x ∈ piece R.board i) (hk : x ∈ piece R.board k) :
    ((R.S i).profile R.boundary j).u x = ((R.S k).profile R.boundary j).u x := by
  rw [(R.S i).read,(R.S k).read]
  refine LinearCell.hull_eq ?_ (R.shared i k ⟨hi,hk⟩)
  rintro _ ⟨n,⟨hn,hn'⟩,rfl⟩
  rw [← (R.S i).read,← (R.S k).read,(R.S i).read_node _ _ hn,(R.S k).read_node _ _ hn']

theorem zero (i : ι) (j : σ) (x : Plane d)
    (hi : x ∈ piece R.board i) (hk : x ∈ frontier (body R.board)) :
    ((R.S i).profile R.boundary j).u x = 0 := by
  rw [(R.S i).read,show (0:ℝ) = linearEval 0 (0:Plane d) x by simp [linearEval]]
  refine LinearCell.hull_eq ?_ (R.boundary_cells i ⟨hi,hk⟩)
  rintro _ ⟨n,⟨hn,hb⟩,rfl⟩
  rw [← (R.S i).read,(R.S i).read_node _ _ hn,ite_eq_right (by
    rintro ⟨rfl,h⟩
    exact h hb)]
  simp [linearEval]

/-- Only geometry and the affine interpolation matrices are used. -/
def shapes : Shapes R.board where
  f i j := (R.S i).profile R.boundary j
  local_eq i j x _ := (R.S i).scaled R.boundary j x
  agree := R.agreement
  zero := R.zero

#print axioms shapes

end SimplexGrid

end NonLocalLib.Application.I6.Graded.Fifth
