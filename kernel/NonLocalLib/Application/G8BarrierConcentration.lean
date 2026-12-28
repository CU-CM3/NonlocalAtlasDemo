module

public import NonLocalLib.Application.G8BarrierHits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential control of a deficit of common neighbors
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids ProbabilityTheory
variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {P : Measure X} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Z : ℕ → X → E} {n : ℕ} {S : Set E} {t b : ℝ}

theorem chernoff (h : Sample P μ Z) (n : ℕ) (hs : MeasurableSet S) (t b : ℝ) :
    P.real {ω | b ≤ t * hits (fun i => Z i ω) n S} ≤
      exp (n * (μ.real S * (exp t - 1)) - b) := by
  let F := fun ω => exp (t * hits (fun i => Z i ω) n S)
  have hm : Measurable F := ((measurable_hits h n hs).const_mul t).exp
  have hi : Integrable F P := by
    apply Integrable.of_bound hm.aestronglyMeasurable (exp (|t| * n))
    filter_upwards with ω
    have hh := hits_bounds (fun i => Z i ω) n S
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (mul_le_mul (le_abs_self _) hh.2 hh.1 (abs_nonneg _))
  have ha := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun ω => (exp_pos _).le) : 0 ≤ᵐ[P] F) hi (exp b)
  unfold F at ha
  simp_rw [exp_le_exp] at ha
  rw [hits_mgf h n hs] at ha
  rw [Real.exp_sub,le_div_iff₀ (exp_pos _),mul_comm,exp_natCast_mul]
  refine ha.trans (pow_le_pow_left₀ ?_ ?_ n)
  · have hp : μ.real S ≤ 1 := (measureReal_mono (subset_univ S)).trans_eq probReal_univ
    nlinarith only [hp,mul_nonneg (measureReal_nonneg (μ := μ) (s := S)) (exp_pos t).le]
  · rw [add_comm]
    exact add_one_le_exp _

theorem lower_tail (h : Sample P μ Z) (n : ℕ) (hs : MeasurableSet S) :
    P.real {ω | hits (fun i => Z i ω) n S ≤ n * μ.real S / 4} ≤
      exp (-(n * μ.real S / 4)) := by
  have he : exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  apply le_trans _ ((chernoff h n hs (-1) (-(n * μ.real S / 4))).trans _)
  · refine measureReal_mono ?_
    intro ω hω
    simp only [mem_ofPred_eq,neg_one_mul,neg_le_neg_iff] at hω ⊢
    exact hω
  · apply exp_le_exp.mpr
    have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ) * μ.real S by positivity)
    linarith only [he']

end NonLocalLib.Application.G8.Barrier
