module

public import NonLocalLib.Application.G8VoidsGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The variational inequality from graph harmonicity, without connectedness
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {V : Type*} [Fintype V] {a : V → V → ℝ}
    {B : Set V} {u v : V → ℝ} {i j : V} {C : ℝ}

def qform (a : V → V → ℝ) (u : V → ℝ) :=
  ∑ i : V, ∑ j : V, a i j * (u j-u i)^2

def laplacian (a : V → V → ℝ) (u : V → ℝ) (i : V) :=
  ∑ j : V, (a i j + a j i) * (u j-u i)

theorem cross (a : V → V → ℝ) (u w : V → ℝ) :
    (∑ i : V, ∑ j : V, a i j * (u j-u i) * (w j-w i)) =
      - ∑ i : V, laplacian a u i * w i := by
  simp_rw [laplacian,Finset.sum_mul,mul_sub (a _ _ * _),Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => a i j * (u j-u i) * w j),
    ← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem solves_min (ha : ∀ i j, 0 ≤ a i j)
    (h : ∀ i, v i = u i ∨ laplacian a u i = 0) :
    qform a u ≤ qform a v := by
  let w := fun i => v i - u i
  have hz : (∑ i : V, ∑ j : V, a i j * (u j-u i) * (w j-w i)) = 0 := by
    rw [cross]
    have hh (i : V) : laplacian a u i * w i = 0 := by
      rcases h i with hi|hi <;> simp [w,hi]
    simp [hh]
  rw [qform,qform,← add_zero (∑ _i : V, _),← mul_zero (2:ℝ),← hz,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  unfold w
  linarith only [mul_nonneg (ha i j) (sq_nonneg ((v j-u j)-(v i-u i)))]

#print axioms solves_min

end NonLocalLib.Application.G8.Barrier
