module

public import NonLocalLib.Application.H9ContinuePolynomial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · A slit-plane certificate for BDF1 through BDF6

On the open unit disc no branch-cut issue arises for the
fractional power in (5). The same sign proof has room to spare
on a larger disc away from the real slit.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real


variable {k : ℕ} {τ : ℝ} {z : ℂ}

theorem bdf_im_step (j : ℕ) (z : ℂ) :
    (bdf (j+1) z).im = (bdf j z).im + ((1-z)^(j+1)).im / ((j:ℝ)+1) := by
  rw [bdf,sum_range_succ,add_im,bdf,show (j:ℂ)+1 = ↑((j:ℝ)+1) by simp,div_ofReal_im]

theorem bdf_im (ha : 1 ≤ k) (hb : k ≤ 6) (z : ℂ) :
    15 * (bdf k z).im = -z.im * test k (1-z.re) (z.im^2) := by
  have hzero : (bdf 0 z).im = 0 := by simp [bdf]
  have h₁ := bdf_im_step 0 z
  have h₂ := bdf_im_step 1 z
  have h₃ := bdf_im_step 2 z
  have h₄ := bdf_im_step 3 z
  have h₅ := bdf_im_step 4 z
  have h₆ := bdf_im_step 5 z
  norm_num [pow_succ,mul_im,mul_re] at h₁ h₂ h₃ h₄ h₅ h₆
  interval_cases k <;>
    simp only [h₆,h₅,h₄,h₃,h₂,h₁,hzero,test] <;> ring

theorem bdf_real {x : ℝ} (ha : 1 ≤ k) (hx : x < 1) :
    0 < (bdf k x).re := by
  have he : bdf k x = ↑(∑ j ∈ range k, (1-x)^(j+1) / ((j:ℝ)+1)) := by
    simp [bdf]
  rw [he,ofReal_re]
  refine sum_pos ?_ ⟨0,mem_range.mpr ha⟩
  intro i _
  exact div_pos (pow_pos (sub_pos.mpr hx) _) (by positivity)

theorem bdf_sign (ha : 1 ≤ k) (hb : k ≤ 6) (hz : ‖z‖ ^ 2 ≤ 17/16) (hi : z.im ≠ 0) :
    (bdf k z).im ≠ 0 := by
  rw [Complex.sq_norm,Complex.normSq_apply] at hz
  have h₁ : -(1/16) ≤ 1-z.re := by
    nlinarith only [hz,sq_nonneg (z.re-17/16),sq_nonneg z.im]
  have h₂ : z.im^2 ≤ cap (1-z.re) := by unfold cap; linarith only [hz]
  have hp : 0 < test k (1-z.re) (z.im^2) := lt_of_lt_of_le zero_lt_one (polynomial_lower ha hb h₁ h₂)
  exact right_ne_zero_of_mul (by rw [bdf_im ha hb]; exact mul_ne_zero (neg_ne_zero.mpr hi) hp.ne' :
    15 * (bdf k z).im ≠ 0)

theorem symbol_slit (ha : 1 ≤ k) (hb : k ≤ 6) (hτ : 0 < τ)
    (hz : ‖z‖ ^ 2 ≤ 17/16) (hr : z.im = 0 → z.re < 1) : symbol k τ z ∈ slitPlane := by
  rw [symbol,← div_eq_inv_mul,mem_slitPlane_iff,div_ofReal_re,div_ofReal_im]
  rcases eq_or_ne z.im 0 with he|he
  · left
    apply div_pos _ hτ
    have hh := bdf_real ha (hr he)
    rwa [show (z.re:ℂ) = z by apply Complex.ext <;> simp [he]] at hh
  · exact .inr (div_ne_zero (bdf_sign ha hb hz he) hτ.ne')

theorem symbol_disc (ha : 1 ≤ k) (hb : k ≤ 6) (hτ : 0 < τ) (z : ℂ) (hz : z ∈ disc) :
    symbol k τ z ∈ slitPlane := by
  rw [disc,Metric.mem_ball,dist_zero_right] at hz
  exact symbol_slit ha hb hτ (by nlinarith [norm_nonneg z]) (fun _ => (re_le_norm z).trans_lt hz)

#print axioms symbol_disc

end NonLocalLib.Application.H9Continue
