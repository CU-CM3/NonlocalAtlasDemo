module

public import NonLocalLib.Application.F1EndpointSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum the triangular array once before taking the final power
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {u : ℕ → ℝ}
open Finset
variable {w v : ℕ → ℝ}

theorem geometric_sum (ht : 0 < θ) (hl : θ ≤ 1) (n : ℕ) :
    ∑ k ∈ range n, decay θ k ≤ geometric/θ := by
  let r := (2:ℝ)^(-(θ/2))
  have h : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  simp_rw [decay_pow]
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr h)).mp
  change (∑ k ∈ range n, r^k)*(1-r) ≤ _
  rw [geom_sum_mul_neg]
  exact (sub_le_self _ (by unfold r;positivity)).trans (geom_bound ht hl)

theorem geometric_reverse (ht : 0 < θ) (hl : θ ≤ 1) (n : ℕ) :
    ∑ k ∈ range (n+1), decay θ (n-k) ≤ geometric/θ := by
  have h := sum_range_reflect (decay θ) (n+1)
  simpa using h.trans_le (geometric_sum ht hl _)

def average (w : ℕ → ℝ) (θ : ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), w k * decay θ (n-k)

theorem sum_average (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    ∑ j ∈ range n, average w 1 j ≤ geometric * ∑ k ∈ range n, w k := by
  have e (j : ℕ) (hj : j ∈ range n) :
      average w 1 j = ∑ k ∈ range n, if k ≤ j then w k*decay 1 (j-k) else 0 := by
    rw [← sum_filter]
    have l : (range n).filter (fun k => k ≤ j) = range (j+1) := by
      ext k
      simp only [mem_filter,Finset.mem_range]
      simp only [Finset.mem_range] at hj
      omega
    rw [l]
    rfl
  rw [sum_congr rfl e,sum_comm,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter]
  have l : (range n).filter (fun j => i ≤ j) = Finset.Ico i n := by
    ext j
    simp only [mem_filter,Finset.mem_range,Finset.mem_Ico,and_comm]
  rw [l,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left,← mul_sum]
  rw [mul_comm geometric]
  exact mul_le_mul_of_nonneg_left (by simpa using geometric_sum zero_lt_one le_rfl (n-i)) (hw _)

end NonLocalLib.Application.F1.Endpoint
