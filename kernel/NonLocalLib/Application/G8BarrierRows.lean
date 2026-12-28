module

public import NonLocalLib.Application.G8VoidsEdge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-sided costs of arbitrary vertices in the weighted graph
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

def part (z : ℕ → E) (L : ι → E) (n : ℕ) (η : ℝ → ℝ)
    (r : ℝ) (w : E → ℝ≥0∞) (u : E → ℝ) (x : E) :=
  ∑ j : Fin n ⊕ ι, bond η r w u x (node z L n j)

theorem partial_cost (i : Fin n ⊕ ι) :
    part z L n η r w u (node z L n i) ≤ total z L n η r w u :=
  Finset.single_le_sum (f := fun a : Fin n ⊕ ι => part z L n η r w u (node z L n a))
    (fun _ _ => zero_le) (Finset.mem_univ i)

omit [Fintype ι] in
theorem bond_sq (hr : 0 < r) (hη : Profile η) (hw : ζ ≤ w x)
    (hx : dist y x ≤ r) (u : E → ℝ) :
    ζ * mismatch u (u x) y ≤ bond η r w u x y := by
  apply mul_le_mul_of_nonneg_right _ zero_le
  have he := hη.near (dist y x/r) ⟨by positivity,(div_le_one hr).mpr hx⟩
  exact hw.trans (le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.mpr he))

theorem row_sum (hr : 0 < r) (hη : Profile η) (hw : ζ ≤ w x)
    {S : Set E} (hs : S ⊆ closedBall x r) :
    (∑ j ∈ Finset.range n, S.indicator (fun y => ζ * mismatch u (u x) y) (z j)) ≤
      part z L n η r w u x := by
  rw [part,Fintype.sum_sum_type,← Fin.sum_univ_eq_sum_range]
  apply le_trans _ le_self_add
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : z j ∈ S
  · rw [indicator_of_mem hj]
    exact bond_sq hr hη hw (mem_closedBall.mp (hs hj)) u
  rw [indicator_of_notMem hj]
  exact zero_le

end NonLocalLib.Application.G8.Barrier
