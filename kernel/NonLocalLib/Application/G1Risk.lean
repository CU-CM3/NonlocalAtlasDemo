module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import NonLocalLib.Kernel.ContractiveExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G1 · Threshold events and conditional regression

Buades, Coll and Morel, PDF pp. 18 and 25. The probability of the
threshold event and the statistical consistency assumptions are kept
separate from these deterministic and conditional calculations.
-/

public section
namespace NonLocalLib.Application.G1Risk
open Filter Topology MeasureTheory Set

-- claim: G1-t3-6@1
/-- On a small-noise event the hard-threshold error is controlled
coordinatewise by the better of the zero and threshold losses.
Sum over finitely many pixels. The complementary tail probability
and Gaussian minimax result are not addressed. In particular this
event estimate is not the unconditional risk inequality (3.8). -/
theorem hard_event {I : Type*} (s : Finset I) (u e : I → ℝ) {r : ℝ}
    (hr : 0 < r) (small : ∀ i ∈ s, |e i| ≤ r/2) :
    (∑ i ∈ s, (u i - (if r ≤ |u i + e i| then u i + e i else 0))^2) ≤
      (9/4) * ∑ i ∈ s, min ((u i)^2) (r^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := small i hi
  have hh := abs_add_le (u i) (e i)
  by_cases keep : r ≤ |u i + e i|
  · rw [ite_eq_left keep, sub_add_cancel_left, neg_sq]
    have h₁ : |e i| ≤ |u i| := by linarith
    have h₂ : |e i| ≤ |r| := by rw [abs_of_pos hr]; linarith
    have hs : (e i)^2 ≤ min ((u i)^2) (r^2) :=
      le_min (sq_le_sq.mpr h₁) (sq_le_sq.mpr h₂)
    linarith [sq_nonneg (e i)]
  · rw [ite_eq_right keep, sub_zero]
    have he := abs_sub_abs_le_abs_sub (u i) (u i + e i)
    rw [sub_add_cancel_left, abs_neg] at he
    have hb : |u i| ≤ |3*r/2| := by rw [abs_of_pos (by positivity : 0 < 3*r/2)]; linarith
    rcases le_total ((u i)^2) (r^2) with hle|hle
    · rw [min_eq_left hle]
      linarith [sq_nonneg (u i)]
    rw [min_eq_right hle]
    linarith [sq_le_sq.mpr hb]

#print axioms hard_event

-- claim: G1-t5-5@1
/-- Pathwise uniform ratio step of Theorem 5.5. On J require a
positive limiting denominator, a bounded regression function, eventual
denominator control and normalized numerator and denominator errors
tending to zero. Obtain uniform convergence of the scaled regression
error. The probabilistic hypotheses yielding those rates are separate. -/
theorem regression_ratio {X : Type*} {J : Set X} {f r : X → ℝ} {G F : ℕ → X → ℝ}
    {d M : ℝ} (hd : 0 < d) (low : ∀ x ∈ J, d ≤ f x)
    (bound : ∀ x ∈ J, |r x| ≤ M)
    {ψ a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (rate : ∀ᶠ n in atTop, ∀ x ∈ J, |F n x - f x| ≤ d/2 ∧
      |ψ n * (F n x - f x)| ≤ a n ∧ |ψ n * (G n x - f x*r x)| ≤ b n) :
    TendstoUniformlyOn (fun n x => ψ n * (G n x / F n x - r x)) (fun _ => 0) atTop J := by
  have hz := (hb.add (ha.mul_const M)).div_const (d/2)
  rw [zero_mul, add_zero, zero_div] at hz
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [rate, hz.eventually (gt_mem_nhds hε)] with n h hn
  intro x hx
  obtain ⟨hf, hF, hG⟩ := h x hx
  have lo : d/2 ≤ F n x := by linarith [(abs_le.mp hf).1, low x hx]
  have hp : 0 < F n x := lt_of_lt_of_le (half_pos hd) lo
  rw [dist_comm, Real.dist_eq, sub_zero,
    show ψ n * (G n x / F n x - r x) =
      (ψ n * (G n x - f x * r x) - ψ n * (F n x - f x) * r x) / F n x by
        field_simp
        ring, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have hb' : |ψ n * (F n x - f x) * r x| ≤ a n * M := by
    rw [abs_mul]
    exact mul_le_mul hF (bound x hx) (abs_nonneg _) ((abs_nonneg _).trans hF)
  refine (abs_sub _ _).trans_lt ?_
  calc
    _ ≤ b n + a n * M := add_le_add hG hb'
    _ < ε * (d/2) := (div_lt_iff₀ (half_pos hd)).mp hn
    _ ≤ ε * F n x := mul_le_mul_of_nonneg_left lo hε.le

#print axioms regression_ratio

-- claim: G1-t5-6@2
/-- Fix a conditional probability law of the center pixel given its
noisy neighborhood. Assume conditional centering of the additive and
multiplicative noise contributions separately. Compute the common
mean and prove the exact excess-risk identity for all constant
predictors within this conditional law. Centering does not follow
from independence of the two noises alone. -/
theorem conditional_square {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U A B : Ω → ℝ}
    (hu : Integrable U P) (hu₂ : Integrable (fun x => U x ^ 2) P)
    (ha : Integrable A P) (hb : Integrable B P)
    (za : (∫ x, A x ∂P) = 0) (zb : (∫ x, B x ∂P) = 0) :
    let m := ∫ x, U x ∂P
    (∫ x, U x + A x + B x ∂P) = m ∧
    ∀ c : ℝ, (∫ x, (U x - c)^2 ∂P) = (∫ x, (U x - m)^2 ∂P) + (c-m)^2 := by
  intro m
  have add : Integrable (fun x => U x + A x) P := hu.add ha
  have aux (c : ℝ) : (∫ x, (U x-c)^2 ∂P) = (∫ x, U x^2 ∂P) - 2*c*m + c^2 := by
    have h : Integrable (fun x => U x^2 - (2*c)*U x) P := hu₂.sub (hu.const_mul _)
    rw [show (fun x => (U x-c)^2) = (fun x => U x^2 - (2*c)*U x + c^2) by funext x; ring,
      integral_add h (integrable_const _), integral_sub hu₂ (hu.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  constructor
  · rw [integral_add add hb, integral_add hu ha, za, zb, add_zero, add_zero]
  · intro c
    rw [aux, aux]
    ring

#print axioms conditional_square

end NonLocalLib.Application.G1Risk
