module

public import NonLocalLib.Application.H9ContinueSymbol
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · A polynomial bound for the BDF symbols of orders 1 to 6

Set t = 1 − Re ζ and s = (Im ζ)². On the enlarged disc
‖ζ‖² ≤ 17/16, s ≤ 2t − t² + 1/16. The imaginary part of the BDF
symbol is −(Im ζ) test(k,t,s)/15. At the upper edge of the allowed
s interval we give exact polynomial certificates using nonnegative
powers of 16t+1 and 16−16t on [−1/16,1], then t−1 on [1,∞).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real


def cap (t : ℝ) := 2*t-t^2+1/16

def test (k : ℕ) (t s : ℝ) : ℝ :=
  match k with
  | 0 => 0
  | 1 => 15
  | 2 => 15+15*t
  | 3 => 15+15*t+15*t^2-5*s
  | 4 => 15+15*t+15*t^2-5*s+15*t^3-15*t*s
  | 5 => 15+15*t+15*t^2-5*s+15*t^3-15*t*s+15*t^4-30*t^2*s+3*s^2
  | _ => 15+15*t+15*t^2-5*s+15*t^3-15*t*s+15*t^4-30*t^2*s+3*s^2+
      15*t^5-50*t^3*s+15*t*s^2

theorem edge3 {t : ℝ} (ht : -(1/16) ≤ t) : 1 ≤ test 3 t (cap t) := by
  rcases le_total t (1:ℝ) with hl|hr
  · have h₁ : 0 ≤ 16*t+1 := by linarith
    have h₂ : 0 ≤ 16-16*t := by linarith
    have he : 0 ≤ 18939904 * (test 3 t (cap t)-1) := by
      rw [show 18939904 * (test 3 t (cap t)-1) =
          881664 * (16-16*t)^2 +
          1937408 * (16*t+1) * (16-16*t) +
          2535424 * (16*t+1)^2 by
        simp only [test,cap]
        ring]
      positivity
    linarith only [he]
  · have h₁ : 0 ≤ t-1 := sub_nonneg.mpr hr
    have he : 0 ≤ 65536 * (test 3 t (cap t)-1) := by
      rw [show 65536 * (test 3 t (cap t)-1) =
          2535424 +
          2949120 * (t-1) +
          1310720 * (t-1)^2 by
        simp only [test,cap]
        ring]
      positivity
    linarith only [he]

theorem edge4 {t : ℝ} (ht : -(1/16) ≤ t) : 1 ≤ test 4 t (cap t) := by
  rcases le_total t (1:ℝ) with hl|hr
  · have h₁ : 0 ≤ 16*t+1 := by linarith
    have h₂ : 0 ≤ 16-16*t := by linarith
    have he : 0 ≤ 321978368 * (test 4 t (cap t)-1) := by
      rw [show 321978368 * (test 4 t (cap t)-1) =
          877344 * (16-16*t)^3 +
          3026432 * (16*t+1) * (16-16*t)^2 +
          2264832 * (16*t+1)^2 * (16-16*t) +
          2473984 * (16*t+1)^3 by
        simp only [test,cap]
        ring]
      positivity
    linarith only [he]
  · have h₁ : 0 ≤ t-1 := sub_nonneg.mpr hr
    have he : 0 ≤ 65536 * (test 4 t (cap t)-1) := by
      rw [show 65536 * (test 4 t (cap t)-1) =
          2473984 +
          4853760 * (t-1) +
          5242880 * (t-1)^2 +
          1966080 * (t-1)^3 by
        simp only [test,cap]
        ring]
      positivity
    linarith only [he]

theorem edge5 {t : ℝ} (ht : -(1/16) ≤ t) : 1 ≤ test 5 t (cap t) := by
  rcases le_total t (1:ℝ) with hl|hr
  · have h₁ : 0 ≤ 16*t+1 := by linarith
    have h₂ : 0 ≤ 16-16*t := by linarith
    have he : 0 ≤ 5473632256 * (test 5 t (cap t)-1) := by
      rw [show 5473632256 * (test 5 t (cap t)-1) =
          878736 * (16-16*t)^4 +
          3814688 * (16*t+1) * (16-16*t)^3 +
          6819008 * (16*t+1)^2 * (16-16*t)^2 +
          1464064 * (16*t+1)^3 * (16-16*t) +
          1590016 * (16*t+1)^4 by
        simp only [test,cap]
        ring]
      positivity
    linarith only [he]
  · have h₁ : 0 ≤ t-1 := sub_nonneg.mpr hr
    have he : 0 ≤ 65536 * (test 5 t (cap t)-1) := by
      rw [show 65536 * (test 5 t (cap t)-1) =
          1590016 +
          4608000 * (t-1) +
          10600448 * (t-1)^2 +
          9830400 * (t-1)^3 +
          3145728 * (t-1)^4 by
        simp only [test,cap]
        ring]
      positivity
    linarith only [he]

theorem edge6 {t : ℝ} (ht : -(1/16) ≤ t) : 1 ≤ test 6 t (cap t) := by
  rcases le_total t (1:ℝ) with hl|hr
  · have h₁ : 0 ≤ 16*t+1 := by linarith
    have h₂ : 0 ≤ 16-16*t := by linarith
    have he : 0 ≤ 93051748352 * (test 6 t (cap t)-1) := by
      rw [show 93051748352 * (test 6 t (cap t)-1) =
          878411 * (16-16*t)^5 +
          4719424 * (16*t+1) * (16-16*t)^4 +
          9963536 * (16*t+1)^2 * (16-16*t)^3 +
          13826752 * (16*t+1)^3 * (16-16*t)^2 +
          806160 * (16*t+1)^4 * (16-16*t) +
          201216 * (16*t+1)^5 by
        simp only [test,cap]
        ring]
      positivity
    linarith only [he]
  · have h₁ : 0 ≤ t-1 := sub_nonneg.mpr hr
    have he : 0 ≤ 65536 * (test 6 t (cap t)-1) := by
      rw [show 65536 * (test 6 t (cap t)-1) =
          201216 +
          188160 * (t-1) +
          11173888 * (t-1)^2 +
          23920640 * (t-1)^3 +
          18874368 * (t-1)^4 +
          5242880 * (t-1)^5 by
        simp only [test,cap]
        ring]
      positivity
    linarith only [he]

theorem sixth_slope {t : ℝ} (ht : -(1/16) ≤ t) :
    0 ≤ 5+15*t+30*t^2+50*t^3-(6+30*t)*cap t := by
  have h : 0 ≤ (t+1/16) * (t-1/5)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  unfold cap
  linarith only [h,sq_nonneg (t-1/80)]

theorem polynomial_lower {k : ℕ} {t s : ℝ} (ha : 1 ≤ k) (hb : k ≤ 6)
    (ht : -(1/16) ≤ t) (hs : s ≤ cap t) : 1 ≤ test k t s := by
  have hh : 0 ≤ cap t-s := sub_nonneg.mpr hs
  have hp : 0 ≤ 5+15*t := by linarith
  have hd : 0 ≤ 5+15*t+30*t^2-6*cap t := by
    unfold cap
    linarith only [ht,sq_nonneg t]
  interval_cases k
  · norm_num [test]
  · simp only [test]
    linarith only [ht]
  · have he := edge3 ht
    simp only [test] at he ⊢
    linarith only [he,hs]
  · have he := edge4 ht
    simp only [test] at he ⊢
    linarith only [he,mul_nonneg hp hh]
  · have he := edge5 ht
    simp only [test] at he ⊢
    linarith only [he,mul_nonneg hd hh,sq_nonneg (cap t-s)]
  · have he := edge6 ht
    simp only [test] at he ⊢
    linarith only [he,mul_nonneg (sixth_slope ht) hh,
      mul_nonneg (show 0 ≤ 3+15*t by linarith) (sq_nonneg (cap t-s))]

#print axioms polynomial_lower

end NonLocalLib.Application.H9Continue
