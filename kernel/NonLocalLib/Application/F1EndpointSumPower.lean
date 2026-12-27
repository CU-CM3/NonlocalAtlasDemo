module

public import NonLocalLib.Application.F1EndpointYoung
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform critical power for finite partial sums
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

def charge (θ p : ℝ) := (geometric/θ)^(p-1)

theorem charge_pos (ht : 0 < θ) (p : ℝ) : 0 < charge θ p :=
  Real.rpow_pos_of_pos (div_pos (zero_lt_one.trans_le geom_one) ht) _

theorem summand (hv : ∀ i, 0 ≤ v i) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (ht : 0 < θ) (hl : θ ≤ 1) (n : ℕ) :
    mass n * (∑ k ∈ range (n+1), v k)^(p/θ) ≤
      (charge θ p)^θ⁻¹ * (average (cost v θ p) θ n)^θ⁻¹ := by
  have hs := sum_nonneg (s := range (n+1)) (f := v) (fun i _ => hv i)
  have h : 0 ≤ mass n^θ * (∑ k ∈ range (n+1), v k)^p :=
    mul_nonneg (Real.rpow_nonneg (mass_pos _).le _) (Real.rpow_nonneg hs _)
  have e := Real.rpow_le_rpow h (hardy_power hv hp hp' ht hl n) (inv_pos.mpr ht).le
  have hw := cost_nn hv θ p
  change _ ≤ (charge θ p * average (cost v θ p) θ n)^θ⁻¹ at e
  rw [Real.mul_rpow (Real.rpow_nonneg (mass_pos _).le _) (Real.rpow_nonneg hs _),
    Real.rpow_rpow_inv (mass_pos _).le ht.ne',← Real.rpow_mul hs,← div_eq_mul_inv,
    Real.mul_rpow (charge_pos ht p).le (average_nn hw _ _)] at e
  exact e

theorem critical_sum (hv : ∀ i, 0 ≤ v i) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (ht : 0 < θ) (hl : θ ≤ 1) (N : ℕ) :
    (∑ n ∈ range N, mass n * (∑ k ∈ range (n+1), v k)^(p/θ))^θ ≤
      charge θ p * (geometric * ∑ i ∈ range N, cost v θ p i) := by
  have hw := cost_nn hv θ p
  have h (n) := mul_nonneg (mass_pos n).le (Real.rpow_nonneg
    (sum_nonneg (s := range (n+1)) (f := v) (fun i _ => hv i)) (p/θ))
  refine (Real.rpow_le_rpow (sum_nonneg (fun i _ => h i))
    (sum_le_sum (fun i _ => summand hv hp hp' ht hl i)) ht.le).trans ?_
  have hs := sum_nonneg (s := range N) (fun i _ => Real.rpow_nonneg
    (average_nn hw θ i) θ⁻¹)
  rw [← mul_sum,Real.mul_rpow (Real.rpow_nonneg (charge_pos ht p).le _) hs,
    Real.rpow_inv_rpow (charge_pos ht p).le ht.ne']
  exact mul_le_mul_of_nonneg_left (young_root hw ht hl N) (charge_pos ht p).le

end NonLocalLib.Application.F1.Endpoint
