module

public import NonLocalLib.Kernel.PowerTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The p-energy test with arbitrary signs at both endpoints

The cutoff is allowed to change sign. Its absolute value occurs in the
test, but the localized energy retains the original signs.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SignedTest
open PowerTest Real

variable {p x y f g m M d : ℝ}

def cost (p : ℝ) := (2*p)^p * 2^p + 1

theorem loss (hp : 1 < p) (hx : |x| ≤ M) (hf : 0 ≤ f) (hle : f ≤ m)
    (hd : m - f ≤ d) :
    x*m^p - x*f^p ≤ p * m^(p-1) * M * d := by
  have hm := hf.trans hle
  have hM := (abs_nonneg x).trans hx
  have h0 := (zero_lt_one.trans hp).le
  have h := (cutoff hp hf hle).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have h' := mul_le_mul_of_nonneg_right ((le_abs_self x).trans hx)
    (sub_nonneg.mpr (rpow_le_rpow hf hle h0))
  linarith only [h',mul_le_mul_of_nonneg_left h hM]

theorem ordered (hp : 1 < p) (h : y ≤ x) (f g : ℝ) :
    |x*f - y*g|^p ≤ 2^p *
      (2 * flux p x y * (x*|f|^p - y*|g|^p) +
        cost p * max |x| |y| ^ p * |f-g|^p) := by
  let m := max |f| |g|
  let M := max |x| |y|
  let a := (x-y)*m
  let b := M*|f-g|
  have h0 := (zero_lt_one.trans hp).le
  have hx : |x| ≤ M := le_max_left _ _
  have hy : |y| ≤ M := le_max_right _ _
  have hf : |f| ≤ m := le_max_left _ _
  have hg : |g| ≤ m := le_max_right _ _
  have hM := (abs_nonneg _).trans hx
  have hm := (abs_nonneg _).trans hf
  have hd := sub_nonneg.mpr h
  have ha : 0 ≤ a := mul_nonneg hd hm
  have hb : 0 ≤ b := mul_nonneg hM (abs_nonneg _)
  have hdist : |x*f - y*g| ≤ a + b := by
    calc
      _ ≤ |x*f-y*f| + |y*f-y*g| := abs_sub_le _ _ _
      _ ≤ _ := by
        rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hd]
        exact add_le_add (mul_le_mul_of_nonneg_left hf hd)
          (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
  have df : m - |f| ≤ |f-g| := by
    rw [sub_le_iff_le_add]
    exact max_le (le_add_of_nonneg_left (abs_nonneg _)) (by
      simpa [abs_sub_comm g f] using (abs_sub_le g f 0))
  have dg : m - |g| ≤ |f-g| := by
    rw [sub_le_iff_le_add]
    exact max_le (by simpa using (abs_sub_le f g 0))
      (le_add_of_nonneg_left (abs_nonneg _))
  have hneg : |-y| ≤ M := by rwa [abs_neg]
  have htest : (x-y)*m^p - p*m^(p-1)*(2*b) ≤ x*|f|^p - y*|g|^p := by
    unfold b
    linarith only [loss hp hx (abs_nonneg _) hf df,loss hp hneg (abs_nonneg _) hg dg]
  have htest' : a^p - p*a^(p-1)*(2*b) ≤ (x-y)^(p-1) * (x*|f|^p - y*|g|^p) := by
    unfold a
    rw [mul_rpow hd hm, mul_rpow hd hm, split_power hp hd]
    linarith only [mul_le_mul_of_nonneg_left htest (rpow_nonneg hd (p-1))]
  have hu := absorb hp ha (show 0 ≤ 2*b by positivity)
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hb] at hu
  apply (rpow_le_rpow (abs_nonneg _) hdist h0).trans
  apply (sum_power h0 ha hb).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [positive hp h,cost,mul_assoc ((2*p)^p * 2^p + 1), ← mul_rpow hM (abs_nonneg _)]
  change a^p + b^p ≤ 2 * (x-y)^(p-1) * (x*|f|^p - y*|g|^p) +
    ((2*p)^p * 2^p + 1) * b^p
  linarith only [htest',hu]

theorem interior (hp : 1 < p) (x y f g : ℝ) :
    |x*f - y*g|^p ≤ 2^p *
      (2 * flux p x y * (x*|f|^p - y*|g|^p) +
        cost p * max |x| |y| ^ p * |f-g|^p) := by
  rcases le_total y x with h|h
  · exact ordered hp h f g
  have r := ordered hp h g f
  rw [swap p x y,abs_sub_comm (y*g),max_comm |y|,abs_sub_comm g,mul_neg,neg_mul,
    ← mul_neg,neg_sub] at r
  exact r

theorem exterior (hp : 1 < p) (x y : ℝ) : -(|y|^(p-1) * |x|) ≤ flux p x y * x := by
  have pos (a b : ℝ) (ha : 0 ≤ a) : -(|b|^(p-1) * |a|) ≤ flux p a b * a := by
    have he := PowerTest.exterior hp a b (show (0:ℝ) ≤ 1 by norm_num)
    have hclip : clip a = a := max_eq_left ha
    rw [one_rpow,mul_one,hclip] at he
    rw [abs_of_nonneg ha]
    exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
      (rpow_le_rpow (nonneg _) (show clip b ≤ |b| from
        max_le (le_abs_self _) (abs_nonneg _)) (sub_nonneg.mpr hp.le)) ha)) he
  rcases le_total 0 x with h|h
  · exact pos x y h
  have h' := pos (-x) (-y) (neg_nonneg.mpr h)
  have he : flux p (-x) (-y) = -flux p x y := by
    simp only [flux,neg_sub_neg,neg_sub]
  rwa [abs_neg,abs_neg,he,neg_mul_neg] at h'

end NonLocalLib.Kernel.SignedTest
