module

public import NonLocalLib.Application.N14OddIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N14 · Paired Lévy densities at the interior odd nodes

The normalization by n^p lets the calculation at the first interior node
cover the entire open order range without a parameter-dependent cutoff.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N14.Quadrature

open Real Set MeasureTheory

/-- Sum of both densities, in units of the density at the node. -/
def pair (n p t : ℝ) := (n/(n-t))^p + (n/(n+t))^p

variable {p n t : ℝ}

theorem pair_lower (hn : 3 ≤ n) (hp : 0 ≤ p) (ht : t ∈ Icc 0 2) :
    2 ≤ pair n p t := by
  have hn₀ : 0 < n := by linarith
  have h₁ : 0 < n-t := by linarith [ht.2]
  have h₂ : 0 < n+t := by linarith [ht.1]
  let a := (n/(n-t))^p
  let b := (n/(n+t))^p
  have hm : 1 ≤ a*b := by
    unfold a b
    rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm]
    apply Real.one_le_rpow _ hp
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [sq_nonneg t]
  have hs : 0 ≤ a+b := by unfold a b; positivity
  change 2 ≤ a + b
  nlinarith [sq_nonneg (a-b)]

theorem third_upper (hp : 1 ≤ p) (hp' : p ≤ 3) (ht : t ∈ Icc 1 2) :
    pair 3 p t ≤ 27/(3-t)^3 + 3/4 := by
  have h₁ : 0 < 3-t := by linarith [ht.2]
  have h₂ : 0 < 3+t := by linarith [ht.1]
  apply add_le_add
  · have hh : 1 ≤ 3/(3-t) := (le_div_iff₀ h₁).2 (by linarith [ht.1])
    refine (rpow_le_rpow_of_exponent_le hh hp').trans ?_
    norm_num [div_pow]
  · have hh : 3/(3+t) ≤ 3/4 := (div_le_iff₀ h₂).2 (by linarith [ht.1])
    refine (rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hp).trans ?_
    rwa [Real.rpow_one]

theorem far_upper (hn : 4 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 3) (ht : t ∈ Icc 1 2) :
    pair n p t ≤ 9 := by
  have hn₀ : 0 < n := by linarith
  have h₁ : 0 < n-t := by linarith [ht.2]
  have h₂ : 0 < n+t := by linarith [ht.1]
  have hm : n/(n-t) ≤ 2 := (div_le_iff₀ h₁).2 (by linarith [ht.2])
  have h₃ : (n/(n-t))^p ≤ 8 := by
    refine (rpow_le_rpow (by positivity) hm hp).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp').trans ?_
    norm_num
  have h₄ : (n/(n+t))^p ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_iff₀ h₂).2 (by linarith [ht.1])) hp
  unfold pair
  linarith

theorem pair_int (hn : 3 ≤ n) (p : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2)
    (hab : a ≤ b) : IntervalIntegrable (fun t => oddBasis t * pair n p t) volume a b := by
  have hn₀ : 0 < n := by linarith
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  refine odd_cont.continuousOn.mul ?_
  intro t ht
  have h₁ : 0 < n-t := by linarith [ht.2]
  have h₂ : 0 < n+t := by linarith [ht.1]
  apply ContinuousAt.continuousWithinAt
  unfold pair
  fun_prop (disch := first | (left; positivity) | positivity)

theorem front_bound (hn : 3 ≤ n) (hp : 0 ≤ p) :
    2 * (∫ t in (0:ℝ)..1, oddBasis t) ≤
    ∫ t in (0:ℝ)..1, oddBasis t * pair n p t := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((odd_cont.intervalIntegrable _ _).const_mul _)
    (pair_int hn p le_rfl (by norm_num) zero_le_one)
  intro t ht
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (pair_lower hn hp ⟨ht.1, by linarith [ht.2]⟩) (odd_left ht)

theorem tail_three (hp : 1 ≤ p) (hp' : p ≤ 3) :
    27 * (∫ t in (1:ℝ)..2, pole t) + 3/4 * (∫ t in (1:ℝ)..2, oddBasis t) ≤
    ∫ t in (1:ℝ)..2, oddBasis t * pair 3 p t := by
  have b := (odd_cont.intervalIntegrable (μ := volume) 1 2).const_mul (3/4)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (pole_int.const_mul 27) b]
  apply intervalIntegral.integral_mono_on (by norm_num) ((pole_int.const_mul 27).add b)
    (pair_int le_rfl p zero_le_one le_rfl (by norm_num))
  intro t ht
  apply le_trans _ (mul_le_mul_of_nonpos_left (third_upper hp hp' ht) (odd_right ht))
  unfold pole
  apply le_of_eq
  ring

theorem tail_far (hn : 4 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 3) :
    9 * (∫ t in (1:ℝ)..2, oddBasis t) ≤
    ∫ t in (1:ℝ)..2, oddBasis t * pair n p t := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((odd_cont.intervalIntegrable _ _).const_mul _)
    (pair_int (by linarith) p zero_le_one le_rfl (by norm_num))
  intro t ht
  rw [mul_comm 9]
  exact mul_le_mul_of_nonpos_left (far_upper hn hp hp' ht) (odd_right ht)

-- claim: N14-t4-1@2
/-- Section 3.3, p. 11. For the signed quadratic basis, the paired integral
is strictly positive for every interior odd node and every 0 < α < 2
with p = 1 + α. This proves a weight sign used in the maximum principle. -/
theorem odd_interior (hn : n = 3 ∨ 4 ≤ n) (hp : 1 ≤ p) (hp' : p ≤ 3) :
    0 < ∫ t in (0:ℝ)..2, oddBasis t * pair n p t := by
  have hn' : 3 ≤ n := by rcases hn with rfl|h <;> linarith
  have hp₀ : 0 ≤ p := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (pair_int hn' p le_rfl (by norm_num) zero_le_one)
    (pair_int hn' p zero_le_one le_rfl (by norm_num))]
  rcases hn with rfl|h
  · exact third_margin.trans_le (add_le_add (front_bound hn' hp₀) (tail_three hp hp'))
  · apply lt_of_lt_of_le _ (add_le_add (front_bound hn' hp₀) (tail_far h hp₀ hp'))
    rw [odd_front, odd_back]
    norm_num

#print axioms odd_interior

end NonLocalLib.Application.N14.Quadrature
