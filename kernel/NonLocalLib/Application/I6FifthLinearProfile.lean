module

public import NonLocalLib.Application.I6FifthAffineShape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dirichlet nodal values on each physical simplex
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

variable (b : σ → Prop) (j : σ)

def intercept := if j ∈ L.nodes ∧ ¬ b j then L.a j else 0

def gradientOrZero := if j ∈ L.nodes ∧ ¬ b j then L.g j else 0

def profile := First.lift (Sheet.planeField (L.intercept b j) (L.gradientOrZero b j))

theorem read (x : Plane d) :
    (L.profile b j).u x = linearEval (L.intercept b j) (L.gradientOrZero b j) x := rfl

theorem scaled (x : Plane d) :
    ((L.profile b j).u x,h • (L.profile b j).grad x) =
      if j ∈ L.nodes ∧ ¬ b j then L.phi j x else 0 := by
  change (linearEval (L.intercept b j) (L.gradientOrZero b j) x,h • L.gradientOrZero b j) = _
  rw [intercept,gradientOrZero]
  split
  · rfl
  · simp [linearEval]

theorem read_node {k : σ} (hk : k ∈ L.nodes) :
    (L.profile b j).u (v k) = if k = j ∧ ¬ b j then 1 else 0 := by
  rw [L.read,intercept,gradientOrZero]
  by_cases hj : j ∈ L.nodes ∧ ¬ b j
  · rw [ite_eq_left hj,ite_eq_left hj,L.values j hj.1 k hk]
    simp [hj.2]
  rw [ite_eq_right hj,ite_eq_right hj,ite_eq_right (by
    rintro ⟨rfl,hb⟩
    exact hj ⟨hk,hb⟩)]
  simp [linearEval]

#print axioms read_node

end LinearCell

end NonLocalLib.Application.I6.Graded.Fifth
