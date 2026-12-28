module

public import NonLocalLib.Application.I6FifthGlue
public import NonLocalLib.Application.I6FifthJoin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Building continuous nodal functions from their cell formulas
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

/-- Only classical data on individual closed cells. The values match
on shared faces and vanish on the exterior boundary. No global
differentiability or Sobolev membership is assumed. -/
structure Shapes (T : Board d h C N ι σ) where
  f : ι → σ → First d
  local_eq : ∀ i j x, x ∈ piece T i →
    ((f i j).u x, h • (f i j).grad x) =
      if j ∈ (T.S i).nodes ∧ ¬ T.boundary j then (T.S i).phi j x else 0
  agree : ∀ i k j x, x ∈ piece T i → x ∈ piece T k → (f i j).u x = (f k j).u x
  zero : ∀ i j x, x ∈ piece T i → x ∈ frontier (body T) → (f i j).u x = 0

namespace Shapes
variable (P : Shapes T)

theorem cell {x : Plane d} (hx : x ∈ body T) : ∃ i, x ∈ piece T i := mem_iUnion.mp hx

def value (j : σ) (x : Plane d) :=
  if h : x ∈ body T then (P.f (cell h).choose j).u x else 0

theorem piece_eq (i : ι) (j : σ) {x : Plane d} (hx : x ∈ piece T i) :
    P.value j x = (P.f i j).u x := by
  rw [value,dite_eq_left (piece_sub T i hx)]
  exact P.agree _ _ _ _ (cell (piece_sub T i hx)).choose_spec hx

theorem vanish (j : σ) {x : Plane d} (hx : x ∉ interior (body T)) : P.value j x = 0 := by
  by_cases ht : x ∈ body T
  · obtain ⟨i,hi⟩ := cell ht
    rw [P.piece_eq i j hi]
    exact P.zero i j x hi ⟨subset_closure ht,hx⟩
  rw [value,dite_eq_right ht]

theorem grad_bound (i : ι) (j : σ) {x : Plane d} (hx : x ∈ piece T i) :
    ‖(P.f i j).grad x‖ ≤ C/h := by
  have he : ‖((P.f i j).u x,h • (P.f i j).grad x)‖ ≤ C := by
    rw [P.local_eq _ _ _ hx]
    split
    · rename_i h
      exact (T.S i).bound _ h.1 _ hx
    rw [norm_zero]
    exact T.bound
  rw [Prod.norm_def,norm_smul,Real.norm_of_nonneg T.positive.le] at he
  rw [le_div_iff₀ T.positive,mul_comm]
  exact (le_max_right _ _).trans he

theorem on_cell (i : ι) (j : σ) {x y : Plane d} (hx : x ∈ piece T i)
    (hy : y ∈ piece T i) : dist (P.value j y) (P.value j x) ≤ C/h * dist y x := by
  rw [P.piece_eq i j hy,P.piece_eq i j hx,dist_eq_norm,dist_eq_norm]
  apply (T.K i).R.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => ((P.f i j).derivative z).hasFDerivWithinAt) _ hx hy
  intro z hz
  change ‖InnerProductSpace.toDual ℝ (Plane d) ((P.f i j).grad z)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact P.grad_bound i j hz

#print axioms on_cell

end Shapes

end NonLocalLib.Application.I6.Graded.Fifth
