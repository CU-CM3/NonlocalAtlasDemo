module

public import NonLocalLib.Application.H7SideCone
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No loss of sector angle at the highest L1 frequency
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {x ζ z w : ℂ} {C D K r t τ d s α : ℝ}
variable {j : ℝ}

theorem sign_sin (hj : |j| = 1) (ht : 0 ≤ j*t) (hr : |t| ≤ π) :
    j*sin t = |sin t| := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hj with rfl|rfl
  · rw [one_mul] at ht ⊢
    exact (abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht
      ((le_abs_self _).trans hr))).symm
  · have ht' : 0 ≤ -t := by simpa using ht
    have h := sin_nonneg_of_nonneg_of_le_pi ht' ((neg_le_abs _).trans hr)
    rw [sin_neg] at h
    rw [neg_one_mul,abs_of_nonpos (by linarith)]

theorem tick_lower (hx : Cone (d/2) j x) (hj : |j| = 1) (hd : 0 ≤ d)
    (hr : |x.im| ≤ π) : cos x.im ≤ exp x.re + d*(j*sin x.im) := by
  rw [sign_sin hj hx.side hr]
  rcases le_total |x.im| (π/2) with a|a
  · have h : |x.im| ≤ 2*|sin x.im| := by
      have g := Real.mul_abs_le_abs_sin a
      rw [div_mul_eq_mul_div] at g
      nlinarith [(div_le_iff₀ pi_pos).mp g,Real.pi_lt_four,abs_nonneg (sin x.im)]
    have e := hx.lower
    rw [hx.nonneg hj] at e
    linarith [mul_le_mul_of_nonneg_left h hd,Real.add_one_le_exp x.re,cos_le_one x.im]
  · have h := cos_nonpos_of_pi_div_two_le_of_le a (by linarith [pi_pos])
    rw [cos_abs] at h
    exact h.trans (by positivity)

theorem tick_cone (hx : Cone (d/2) j x) (hj : |j| = 1) (hd : 0 ≤ d)
    (hr : |x.im| ≤ π) (hn : tick x ≠ 0) : Cone d (-j) ((tick x)⁻¹+1) := by
  have h₁ : 0 ≤ j*(tick x).im := by
    simp only [tick,Complex.sub_im,Complex.one_im,sub_zero,Complex.exp_im]
    rw [mul_left_comm,sign_sin hj hx.side hr]
    positivity
  have h₂ : 0 ≤ (tick x).re + Complex.normSq (tick x) + d*(j*(tick x).im) := by
    simp only [Complex.normSq_apply,tick,Complex.sub_re,Complex.one_re,Complex.sub_im,
      Complex.one_im,sub_zero,Complex.exp_im,Complex.exp_re]
    have h := mul_le_mul_of_nonneg_left (tick_lower hx hj hd hr) (exp_pos x.re).le
    linarith [congrArg (fun v => (exp x.re)^2*v) (Real.sin_sq_add_cos_sq x.im)]
  have p : 0 < Complex.normSq (tick x) := Complex.normSq_pos.mpr hn
  constructor
  · rw [Complex.add_im,Complex.one_im,add_zero,Complex.inv_im,← mul_div_assoc,neg_mul_neg]
    exact div_nonneg h₁ p.le
  · rw [Complex.add_im,Complex.one_im,add_zero,Complex.add_re,Complex.one_re,Complex.inv_re,
      Complex.inv_im,← mul_div_assoc,neg_mul_neg,← mul_div_assoc,← div_self p.ne',
      ← add_div,← add_div]
    exact div_nonneg h₂ p.le

end NonLocalLib.Application.H7.OneSided
