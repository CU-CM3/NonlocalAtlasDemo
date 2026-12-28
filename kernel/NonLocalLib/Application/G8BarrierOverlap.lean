module

public import NonLocalLib.Application.G8BarrierRows
public import NonLocalLib.Application.G8BarrierConcentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two rows at a common neighbor control the squared jump
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids
variable {E ι : Type*} [MetricSpace E] [Fintype ι]
    {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {u : E → ℝ} {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞}
    {M ζ : ℝ≥0∞} {x y : E}

omit [Fintype ι] [MetricSpace E] in
theorem through (u : E → ℝ) (x y p : E) :
    ENNReal.ofReal ((u x-u y)^2/2) ≤ mismatch u (u x) p + mismatch u (u y) p := by
  rw [mismatch,mismatch,← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [sq_nonneg (u x + u y - 2*u p)]

omit [Fintype ι] [MetricSpace E] in
theorem constant_sum (z : ℕ → E) (n : ℕ) (S : Set E) (c : ℝ≥0∞) :
    ENNReal.ofReal (hits z n S) * c =
      ∑ j ∈ Finset.range n, S.indicator (fun _ => c) (z j) := by
  have hh (i : ℕ) (_ : i ∈ Finset.range n) : 0 ≤ S.indicator (fun _ => (1:ℝ)) (z i) :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  rw [hits,ENNReal.ofReal_sum_of_nonneg hh,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : z j ∈ S <;> simp [hj]

/-- A common region can be any measurable cell or ball. There is no
lower bound on the smaller of two individual differences. -/
theorem two_rows (hr : 0 < r) (hη : Profile η) (hw : ζ ≤ w x) (hw' : ζ ≤ w y)
    {S : Set E} (hs : S ⊆ closedBall x r) (hs' : S ⊆ closedBall y r) :
    ENNReal.ofReal (hits z n S) * (ζ * ENNReal.ofReal ((u x-u y)^2/2)) ≤
      part z L n η r w u x + part z L n η r w u y := by
  rw [constant_sum]
  apply le_trans _ (add_le_add (row_sum hr hη hw hs) (row_sum hr hη hw' hs'))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : z j ∈ S
  · simp only [indicator_of_mem hj, ← mul_add]
    exact mul_le_mul_of_nonneg_left (through u x y _) zero_le
  simp only [indicator_of_notMem hj,add_zero,le_refl]

theorem combined (hr : 0 < r) (hη : Profile η)
    {i j : Fin n ⊕ ι} (hi : node z L n i = x) (hj : node z L n j = y)
    (hw : ζ ≤ w x) (hw' : ζ ≤ w y)
    {S : Set E} (hs : S ⊆ closedBall x r) (hs' : S ⊆ closedBall y r) :
    ENNReal.ofReal (hits z n S) * (ζ * ENNReal.ofReal ((u x-u y)^2/2)) ≤
      2 * total z L n η r w u := by
  rw [two_mul]
  apply (two_rows (L := L) (z := z) (n := n) (u := u) hr hη hw hw' hs hs').trans
  rw [← hi,← hj]
  exact add_le_add (partial_cost i) (partial_cost j)

#print axioms combined

end NonLocalLib.Application.G8.Barrier
