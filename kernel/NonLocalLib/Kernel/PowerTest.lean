module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise p-energy estimates for a weighted level test

The exponents are real and need only satisfy p > 1. The estimates
avoid dividing by the increment, which may vanish at either endpoint.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PowerTest
open Real Set

variable {p x y f g A B : ℝ}

def clip (a : ℝ) := max a 0

def flux (p a b : ℝ) := clip (a-b) ^ (p-1) - clip (b-a) ^ (p-1)

def constant (p : ℝ) := (2*p)^p + 1

theorem nonneg (a : ℝ) : 0 ≤ clip a := le_max_right _ _

theorem swap (p a b : ℝ) : flux p b a = -flux p a b := by simp only [flux,neg_sub]

theorem positive (hp : 1 < p) (h : y ≤ x) : flux p x y = (x-y)^(p-1) := by
  rw [flux,clip,clip,max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),
    zero_rpow (sub_pos.mpr hp).ne',sub_zero]

theorem split_power (hp : 1 < p) (hx : 0 ≤ x) : x^p = x^(p-1) * x := by
  have h := rpow_add_of_nonneg hx (sub_pos.mpr hp).le (show (0:ℝ) ≤ 1 by norm_num)
  rwa [sub_add_cancel,rpow_one] at h

theorem cutoff (hp : 1 < p) (hf : 0 ≤ f) (h : f ≤ g) :
    g^p - f^p ≤ p * g^(p-1) * (g - f) := by
  rcases h.eq_or_lt with rfl | h
  · simp
  have hpos : 0 ≤ p := le_trans zero_le_one hp.le
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun s => s^p)
    (fun s => p * s^(p-1)) h (continuous_rpow_const hpos).continuousOn
    (fun _ _ => hasDerivAt_rpow_const (Or.inr hp.le))
  have he' := (eq_div_iff (sub_pos.mpr h).ne').mp he
  rw [← he']
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (hf.trans ht.1.le) ht.2.le
      (sub_nonneg.mpr hp.le)) hpos) (sub_pos.mpr h).le

theorem absorb (hp : 1 < p) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    2 * p * A^(p-1) * B ≤ A^p + (2*p)^p * B^p := by
  have h : 0 ≤ p := le_trans zero_le_one hp.le
  have hprod : 0 ≤ 2*p*B := by positivity
  rw [← mul_rpow (by positivity) hb]
  by_cases hc : 2*p*B ≤ A
  · have he := mul_le_mul_of_nonneg_left hc (rpow_nonneg ha (p-1))
    rw [split_power hp ha]
    linarith only [he, rpow_nonneg hprod p]
  · have he := mul_le_mul_of_nonneg_right
      (rpow_le_rpow ha (le_of_not_ge hc) (sub_nonneg.mpr hp.le)) hprod
    rw [split_power hp hprod]
    linarith only [he, rpow_nonneg ha p]

theorem sum_power {p : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (A+B)^p ≤ 2^p * (A^p+B^p) := by
  rcases le_total A B with h|h
  · have hu := rpow_le_rpow (add_nonneg ha hb) (show A+B ≤ 2*B by linarith) hp
    rw [mul_rpow (by norm_num) hb] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (rpow_nonneg ha p)) (by positivity))
  · have hu := rpow_le_rpow (add_nonneg ha hb) (show A+B ≤ 2*A by linarith) hp
    rw [mul_rpow (by norm_num) ha] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (rpow_nonneg hb p)) (by positivity))

theorem active (hp : 1 < p) (h : y ≤ x) (hy : 0 ≤ y) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    |x*f - y*g|^p ≤ 2^p *
      (2 * (x-y)^(p-1) * (x*f^p - y*g^p) + constant p * x^p * |f-g|^p) := by
  let m := max f g
  let a := (x-y)*m
  let b := x*|f-g|
  have hx := hy.trans h
  have h0 : 0 ≤ p := le_trans zero_le_one hp.le
  have hd := sub_nonneg.mpr h
  have hm : 0 ≤ m := hf.trans (le_max_left _ _)
  have ha : 0 ≤ a := mul_nonneg hd hm
  have hb : 0 ≤ b := mul_nonneg hx (abs_nonneg _)
  have hdist : |x*f - y*g| ≤ a+b := by
    calc
      _ ≤ |x*f-x*g| + |x*g-y*g| := abs_sub_le _ _ _
      _ ≤ _ := by
        rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hd,
          abs_of_nonneg hg,add_comm]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (le_max_right _ _) hd) _
  have hmf : m-f ≤ |f-g| := by
    unfold m
    rw [sub_le_iff_le_add]
    apply max_le
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · linarith only [neg_le_abs (f-g)]
  have hc := (cutoff hp hf (show f ≤ m from le_max_left _ _)).trans
    (mul_le_mul_of_nonneg_left hmf (mul_nonneg h0 (rpow_nonneg hm _)))
  have htest : (x-y)*m^p - p*m^(p-1)*b ≤ x*f^p - y*g^p := by
    unfold b
    linarith only [mul_le_mul_of_nonneg_left hc hx, mul_le_mul_of_nonneg_left
      (rpow_le_rpow hg (show g ≤ m from le_max_right _ _) h0) hy]
  have htest' : a^p - p*a^(p-1)*b ≤ (x-y)^(p-1) * (x*f^p - y*g^p) := by
    unfold a
    rw [mul_rpow hd hm, mul_rpow hd hm, split_power hp hd]
    linarith only [mul_le_mul_of_nonneg_left htest (rpow_nonneg hd (p-1))]
  apply (rpow_le_rpow (abs_nonneg _) hdist h0).trans
  apply (sum_power h0 ha hb).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [constant, mul_assoc ((2*p)^p + 1), ← mul_rpow hx (abs_nonneg _)]
  change a^p + b^p ≤ 2 * (x-y)^(p-1) * (x*f^p - y*g^p) + ((2*p)^p+1)*b^p
  linarith only [htest', absorb hp ha hb]

theorem clipped_order (hp : 1 < p) (h : y ≤ x) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    |clip x*f - clip y*g|^p ≤ 2^p *
      (2 * flux p x y * (clip x*f^p - clip y*g^p) +
        constant p * max (clip x) (clip y)^p * |f-g|^p) := by
  rw [positive hp h]
  have hp' : 0 < p := zero_lt_one.trans hp
  by_cases hy : 0 ≤ y
  · have hx := hy.trans h
    simp only [clip, max_eq_left hy, max_eq_left hx, max_eq_left h]
    exact active hp h hy hf hg
  have hy' : clip y = 0 := max_eq_right (le_of_not_ge hy)
  let a := clip x
  have ha : 0 ≤ a := nonneg _
  rw [hy',zero_mul,zero_mul,sub_zero,sub_zero,max_eq_left ha,abs_of_nonneg (mul_nonneg ha hf)]
  have hx : a ≤ x - y := max_le (by linarith) (sub_nonneg.mpr h)
  have he : (a*f)^p ≤ (x-y)^(p-1)*(a*f^p) := by
    rw [mul_rpow ha hf, split_power hp ha, mul_assoc]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow ha hx (sub_nonneg.mpr hp.le))
      (by positivity)
  have h2 : (1:ℝ) ≤ 2^p := Real.one_le_rpow (by norm_num) hp'.le
  apply he.trans
  apply le_trans _ (le_mul_of_one_le_left _ h2)
  · have hnn : 0 ≤ (x-y)^(p-1) * (a*f^p) := by
      have := sub_nonneg.mpr h
      positivity
    have h0 : 0 ≤ constant p * a^p * |f-g|^p := by unfold constant; positivity
    change _ ≤ 2 * (x-y)^(p-1) * (a*f^p) + constant p * a^p * |f-g|^p
    linarith only [hnn, h0]
  · have := sub_nonneg.mpr h
    have := nonneg x
    unfold constant
    positivity

theorem clipped (hp : 1 < p) (x y : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    |clip x*f - clip y*g|^p ≤ 2^p *
      (2 * flux p x y * (clip x*f^p - clip y*g^p) +
        constant p * max (clip x) (clip y)^p * |f-g|^p) := by
  rcases le_total y x with h|h
  · exact clipped_order hp h hf hg
  have r := clipped_order hp h hg hf
  rw [swap p x y, abs_sub_comm (clip y*g), max_comm (clip y), abs_sub_comm g,
    mul_neg, neg_mul, ← mul_neg, neg_sub] at r
  exact r

/-- A far endpoint costs at most its positive excess to power p−1,
times the test at the near endpoint. -/
theorem exterior (hp : 1 < p) (x y : ℝ) (hf : 0 ≤ f) :
    -(clip y^(p-1) * (clip x * f^p)) ≤ flux p x y * (clip x * f^p) := by
  by_cases h : x ≤ 0
  · simp [clip, max_eq_right h]
  have hc : clip (y-x) ≤ clip y :=
    max_le_max_right _ (sub_le_self _ (le_of_not_ge h))
  have h1 := Real.rpow_le_rpow (nonneg _) hc (sub_nonneg.mpr hp.le)
  have h2 := Real.rpow_nonneg (nonneg (x-y)) (p-1)
  rw [← neg_mul]
  apply mul_le_mul_of_nonneg_right
  · rw [flux]
    linarith only [h1,h2]
  · exact mul_nonneg (nonneg _) (Real.rpow_nonneg hf _)

end NonLocalLib.Kernel.PowerTest
