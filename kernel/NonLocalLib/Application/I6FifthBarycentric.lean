module

public import NonLocalLib.Application.I6FifthInradius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine interpolation on the convex hull of the cell vertices
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
open scoped Classical
variable {d : ℕ} {h C : ℝ} {K : Reference.Chart d h} {σ : Type*} {v : σ → Plane d}
namespace LinearCell
variable (L : LinearCell K C v)


def combine (q : σ → ℝ) (x : Plane d) := ∑ i ∈ L.nodes, q i * L.val i x

theorem combine_eq (q : σ → ℝ) (x : Plane d) :
    L.combine q x = linearEval (∑ i ∈ L.nodes, q i * L.a i)
      (∑ i ∈ L.nodes, q i • L.g i) x := by
  simp only [combine,val,linearEval,mul_add,Finset.sum_add_distrib,sum_inner,
    real_inner_smul_left]

theorem at_node (q : σ → ℝ) {j : σ} (hj : j ∈ L.nodes) :
    L.combine q (v j) = q j := by
  unfold combine
  rw [Finset.sum_eq_single_of_mem j hj]
  · rw [L.nodal hj hj,ite_eq_left rfl,mul_one]
  intro i hi hne
  rw [L.nodal hi hj,ite_eq_right (Ne.symm hne),mul_zero]

theorem hull_eq {s : Set (Plane d)} {r t : ℝ} {g w : Plane d}
    (hv : EqOn (linearEval r g) (linearEval t w) s) :
    EqOn (linearEval r g) (linearEval t w) (convexHull ℝ s) := by
  change convexHull ℝ s ⊆ {x | linearEval r g x = linearEval t w x}
  refine convexHull_min hv ?_
  intro x hx y hy a b _ _ he
  change linearEval r g x = linearEval t w x at hx
  change linearEval r g y = linearEval t w y at hy
  change linearEval r g _ = linearEval t w _
  rw [linearEval_mix _ _ _ _ _ _ he,linearEval_mix t w _ _ _ _ he,hx,hy]

theorem interpolate (r : ℝ) (g : Plane d) {x : Plane d} (hx : x ∈ K.R.cell) :
    L.combine (fun j => linearEval r g (v j)) x = linearEval r g x := by
  rw [L.hull] at hx
  rw [L.combine_eq]
  refine hull_eq ?_ hx
  rintro _ ⟨j,hj,rfl⟩
  rw [← L.combine_eq,L.at_node _ hj]

#print axioms interpolate

end LinearCell

end NonLocalLib.Application.I6.Graded.Fifth
