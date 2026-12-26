module

public import NonLocalLib.Application.F4CoverCubes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, dyadic subdivision with closed faces and disjoint interiors
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.ABP
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity Weak
open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L a b s σ c ε δ F : ℝ}
  {u f q H : Space n → ℝ} {x y z w p v : Space n} {Ω : Set (Space n)}

namespace Cube

variable {Q P : Cube n}

abbrev Index (n : ℕ) := Fin n → Bool

def child (Q : Cube n) (e : Index n) : Cube n where
  center := WithLp.toLp 2 fun i =>
    if e i then Q.center i + Q.half/2 else Q.center i - Q.half/2
  half := Q.half/2
  positive := half_pos Q.positive

theorem child_coord (Q : Cube n) (e : Index n) (i : Fin n) :
    (Q.child e).center i =
      if e i then Q.center i + Q.half/2 else Q.center i - Q.half/2 := rfl

theorem child_width (Q : Cube n) (e : Index n) :
    (Q.child e).width = Q.width/2 := by
  simp only [width,child]
  ring

theorem child_body (Q : Cube n) (e : Index n) : (Q.child e).body ⊆ Q.body := by
  intro z hz i
  have h := abs_lt.mp (hz i)
  rw [child_coord,show (Q.child e).half = Q.half/2 from rfl] at h
  have hp := Q.positive
  apply abs_lt.mpr
  split at h <;> constructor <;> linarith

theorem child_lid (Q : Cube n) (e : Index n) : (Q.child e).lid ⊆ Q.lid := by
  rw [← closure_body,← closure_body]
  exact closure_mono (Q.child_body _)

theorem choose_child (hx : x ∈ Q.lid) : ∃ e : Index n, x ∈ (Q.child e).lid := by
  let e : Index n := fun i => decide (Q.center i ≤ x i)
  refine ⟨e,fun i => ?_⟩
  have h := abs_le.mp (hx i)
  rw [child_coord,show (Q.child e).half = Q.half/2 from rfl]
  apply abs_le.mpr
  simp only [e,decide_eq_true_eq]
  split <;> constructor <;> linarith

theorem child_pairwise (Q : Cube n) {e g : Index n} (h : e ≠ g) :
    Disjoint (Q.child e).body (Q.child g).body := by
  refine disjoint_left.mpr ?_
  intro z he hg
  apply h
  funext i
  have hi := abs_lt.mp (he i)
  have hj := abs_lt.mp (hg i)
  rw [child_coord,show (Q.child e).half = Q.half/2 from rfl] at hi
  rw [child_coord,show (Q.child g).half = Q.half/2 from rfl] at hj
  cases h₁ : e i <;> cases h₂ : g i <;> try rfl
  all_goals
    simp [h₁] at hi
    simp [h₂] at hj
    linarith

#print axioms choose_child
#print axioms child_pairwise

end Cube

end NonLocalLib.Application.F4.ABP
