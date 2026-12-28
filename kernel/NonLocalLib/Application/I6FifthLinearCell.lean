module

public import NonLocalLib.Application.I6FifthBoxHub
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine nodal coordinates of a simplex in physical space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
open scoped Classical
variable {d : ℕ} {h C : ℝ} {K : Reference.Chart d h} {σ : Type*} {v : σ → Plane d}

def linearEval (r : ℝ) (g x : Plane d) := r + ⟪g,x⟫

theorem linearEval_mix (r : ℝ) (g x y : Plane d) (a b : ℝ) (he : a+b = 1) :
    linearEval r g (a • x + b • y) =
      a • linearEval r g x + b • linearEval r g y := by
  simp only [linearEval,inner_add_right,real_inner_smul_right,smul_eq_mul]
  linarith only [congrArg (fun t => t * r) he]

/-- The nodal data are the coefficients of an affine interpolation
matrix. The only scale estimate is the geometric inradius condition. -/
structure LinearCell (K : Reference.Chart d h) (C : ℝ) {σ : Type*} (v : σ → Plane d) where
  nodes : Finset σ
  size : (nodes.card:ℝ) ≤ C
  large : 1 ≤ C
  positive : 0 < h
  radius : ∃ z : Plane d, closedBall z (h/C) ⊆ K.R.cell
  hull : K.R.cell = convexHull ℝ (v '' (nodes : Set σ))
  loc : EqOn K.loc id K.R.cell
  a : σ → ℝ
  g : σ → Plane d
  values : ∀ i ∈ nodes, ∀ j ∈ nodes, linearEval (a i) (g i) (v j) = if j = i then 1 else 0

namespace LinearCell
variable (L : LinearCell K C v)

def val (i : σ) (x : Plane d) := linearEval (L.a i) (L.g i) x

theorem nodal {i j : σ} (hi : i ∈ L.nodes) (hj : j ∈ L.nodes) :
    L.val i (v j) = if j = i then 1 else 0 := L.values i hi j hj

theorem range {i : σ} (hi : i ∈ L.nodes) {x : Plane d} (hx : x ∈ K.R.cell) :
    L.val i x ∈ Icc (0:ℝ) 1 := by
  rw [L.hull] at hx
  change x ∈ {x | L.val i x ∈ Icc (0:ℝ) 1}
  refine convexHull_min ?_ ?_ hx
  · rintro _ ⟨j,hj,rfl⟩
    change L.val i (v j) ∈ Icc (0:ℝ) 1
    rw [L.nodal hi hj]
    split <;> simp
  intro y hy z hz a b ha hb he
  change linearEval (L.a i) (L.g i) _ ∈ Icc (0:ℝ) 1
  rw [linearEval_mix _ _ _ _ _ _ he]
  exact convex_Icc (0:ℝ) 1 hy hz ha hb he

#print axioms range

end LinearCell

end NonLocalLib.Application.I6.Graded.Fifth
