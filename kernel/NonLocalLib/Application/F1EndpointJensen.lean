module

public import NonLocalLib.Application.F1EndpointSumEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted power sums without a positive lower bound on the coefficients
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

theorem convex_sum (hp : 1 ≤ p) (hw : ∀ k, 0 ≤ w k) (hv : ∀ k, 0 ≤ v k) (n : ℕ) :
    (∑ k ∈ range n, w k*v k)^p ≤
      (∑ k ∈ range n, w k)^(p-1)*(∑ k ∈ range n, w k*(v k)^p) := by
  let a := ∑ k ∈ range n, w k
  have h : 0 ≤ a := sum_nonneg (fun k _ => hw k)
  rcases h.eq_or_lt with e|e
  · have h₀ (k : ℕ) (hk : k ∈ range n) : w k = 0 :=
      le_antisymm ((single_le_sum (f := w) (fun i _ => hw i) hk).trans e.ge) (hw k)
    rw [sum_eq_zero (f := fun k => w k*v k) (fun i hi => by rw [h₀ i hi,zero_mul]),
      Real.zero_rpow (zero_lt_one.trans_le hp).ne']
    exact mul_nonneg (Real.rpow_nonneg h _) (sum_nonneg fun i _ =>
      mul_nonneg (hw _) (Real.rpow_nonneg (hv _) _))
  have g := (convexOn_rpow hp).map_sum_le (w := fun k => w k/a) (p := v)
    (t := range n) (fun k _ => div_nonneg (hw _) e.le)
    (by rw [← sum_div];exact div_self e.ne') (fun k _ => hv k)
  simp only [smul_eq_mul,div_mul_eq_mul_div,← sum_div] at g
  have h₁ : 0 ≤ ∑ k ∈ range n, w k*v k := sum_nonneg fun i _ => mul_nonneg (hw i) (hv i)
  rw [Real.div_rpow h₁ e.le,div_le_div_iff₀ (by positivity) e] at g
  change _ ≤ a^(p-1)*_
  rw [Real.rpow_sub_one e.ne',div_mul_eq_mul_div,le_div_iff₀ e,mul_comm (a^p)]
  exact g

theorem power_increment (hp : 1 ≤ p) (hx : 0 ≤ x) :
    x^(p-1)*x = x^p := by
  have h := Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hp) zero_le_one
  rwa [sub_add_cancel,Real.rpow_one,eq_comm] at h

end NonLocalLib.Application.F1.Endpoint
