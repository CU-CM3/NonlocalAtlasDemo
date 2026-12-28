module

public import NonLocalLib.Application.H3FifthTransformed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# H3 · Laplace integral of the series on journal p. 629

Use absolute convergence after integration, so that no pointwise
interchange or a priori decay of the Mittag–Leffler function is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Series

open Real MeasureTheory Set
variable {β c : ℝ}

def term (β c : ℝ) (n : ℕ) (t : ℝ) :=
  c^n * (t^((n:ℝ)*β) / Gamma (1 + n*β))

private theorem base (hb : 0 ≤ β) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), t^((n:ℝ)*β) * exp (-t)) = Gamma (1+n*β) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < 1 + (n:ℝ)*β by positivity) (show (0:ℝ) < 1 by norm_num)
  simpa [add_sub_cancel_left] using h

private theorem value (hb : 0 ≤ β) (c : ℝ) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), exp (-t) * term β c n t) = c^n := by
  have h (t : ℝ) : exp (-t) * term β c n t =
      c^n * ((t^((n:ℝ)*β) * exp (-t))/Gamma (1+n*β)) := by unfold term; ring
  simp_rw [h]
  rw [integral_const_mul,integral_div,base hb,div_self (Gamma_pos_of_pos (by positivity)).ne',mul_one]

-- claim: H3-t5-1@1
/-- At Laplace parameter one, integrate the p. 629 series for |c| < 1.
The sign convention here is c = -s for the parameter of the clock.
This computes the normalization test, independently of whether the
clock in (2.3) actually satisfies that series. -/
theorem integrated (hb : 0 ≤ β) (hc : |c| < 1) :
    (∫ t in Ioi (0:ℝ), exp (-t) * ∑' n, term β c n t) = (1-c)⁻¹ := by
  let f (n : ℕ) (t : ℝ) := exp (-t) * term β c n t
  have hi (n : ℕ) : IntegrableOn (f n) (Ioi 0) := by
    have hh : IntegrableOn (fun t => t^((n:ℝ)*β) * exp (-t)) (Ioi 0) := by
      by_contra he
      have e := base hb n
      rw [integral_undef he] at e
      exact (Gamma_pos_of_pos (by positivity)).ne e
    have eq : f n = fun t => c^n * ((t^((n:ℝ)*β) * exp (-t))/Gamma (1+n*β)) := by
      funext t
      unfold f term
      ring
    rw [eq]
    exact (hh.div_const _).const_mul _
  have hsum : Summable fun n => ∫ t in Ioi (0:ℝ), ‖f n t‖ := by
    refine (summable_geometric_of_lt_one (abs_nonneg c) hc).congr fun n => ?_
    refine (value hb |c| n).symm.trans (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have pt : 0 < t := ht
    have hΓ := Gamma_pos_of_pos (show 0 < 1+(n:ℝ)*β by positivity)
    simp only [f,term,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_pos hΓ,
      abs_of_pos (Real.exp_pos _),abs_of_pos (Real.rpow_pos_of_pos pt _)]
  have h := integral_tsum_of_summable_integral_norm (F:=f) hi hsum
  simp_rw [← tsum_mul_left]
  exact h.symm.trans ((tsum_congr (value hb c)).trans
    (hasSum_geometric_of_norm_lt_one (show ‖c‖ < 1 by rwa [Real.norm_eq_abs])).tsum_eq)

#print axioms integrated
end NonLocalLib.Application.H3.Series
