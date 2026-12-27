module

public import NonLocalLib.Application.F1EndpointHardy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The second averaging step avoids a factor exponential in q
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

theorem average_nn (hw : ∀ i, 0 ≤ w i) (θ : ℝ) (n : ℕ) : 0 ≤ average w θ n :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (decay_pos _ _).le

theorem average_power_le (hw : ∀ i, 0 ≤ w i) (ht : 0 < θ) (hl : θ ≤ 1)
    {N : ℕ} (hn : n < N) :
    (average w θ n)^θ⁻¹ ≤
      (∑ i ∈ range N, w i)^(θ⁻¹-1)*average w 1 n := by
  have e : 1 ≤ θ⁻¹ := by rw [← one_div];exact (one_le_div ht).mpr hl
  have t := convex_sum (v := fun k => decay θ (n-k)) e hw (fun i => (decay_pos _ _).le) (n+1)
  simp_rw [decay_inv ht] at t
  exact t.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (sum_nonneg fun i _ => hw i)
      (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => hw i)) (sub_nonneg.mpr e))
    (average_nn hw _ _))

theorem young (hw : ∀ i, 0 ≤ w i) (ht : 0 < θ) (hl : θ ≤ 1)
    (N : ℕ) :
    ∑ n ∈ range N, (average w θ n)^θ⁻¹ ≤ geometric * (∑ i ∈ range N, w i)^θ⁻¹ := by
  have e : 1 ≤ θ⁻¹ := by rw [← one_div];exact (one_le_div ht).mpr hl
  have h := sum_nonneg (s := range N) (f := w) (fun i _ => hw i)
  refine (sum_le_sum (s := range N) fun i hi => average_power_le hw ht hl
    (Finset.mem_range.mp hi)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_average hw N) (Real.rpow_nonneg h _)).trans_eq ?_
  rw [mul_left_comm,power_increment e h]

theorem young_root (hw : ∀ i, 0 ≤ w i) (ht : 0 < θ) (hl : θ ≤ 1) (N : ℕ) :
    (∑ n ∈ range N, (average w θ n)^θ⁻¹)^θ ≤ geometric * ∑ i ∈ range N, w i := by
  have h := sum_nonneg (s := range N) (f := w) (fun i _ => hw i)
  apply (Real.rpow_le_rpow (sum_nonneg (fun i _ =>
    Real.rpow_nonneg (average_nn hw θ i) _)) (young hw ht hl N) ht.le).trans
  rw [Real.mul_rpow (zero_le_one.trans geom_one) (Real.rpow_nonneg h _),Real.rpow_inv_rpow h ht.ne']
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le geom_one hl).trans_eq (Real.rpow_one _)) h

end NonLocalLib.Application.F1.Endpoint
