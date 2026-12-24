module

public import NonLocalLib.Application.N9ProjectionZeroRadial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# N9 · Exact trigonometric and radial moments

Du and Tian, arXiv:1805.08261v2 (2019), (3.9), Remark 6 and Figure 3.1, pp. 6–9.
https://arxiv.org/pdf/1805.08261v2

The two-dimensional coefficients follow by reduction of the cosine
power. In three dimensions one integration gives a rational function
of the degree. The radial integral retains the fractional exponent.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit.WeakKernels
open MeasureTheory Set Real Filter Topology NonLocalLib.Application.N9.FixedHorizon

variable {d : ℕ} {a β t : ℝ}


def planar : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*(n:ℝ)+1) / (2*n+2) * planar n

lemma integral_planar (n : ℕ) :
    (∫ φ in (0 : ℝ)..π/2, cos φ ^ (2*n)) = π/2 * planar n := by
  induction n with
  | zero => simp [planar]
  | succ n ih =>
    rw [Nat.mul_succ, integral_cos_pow (2*n), ih, planar, cos_pi_div_two, sin_zero,
      zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, sub_self, zero_div, zero_add]
    push_cast
    ring

def theta (d i : ℕ) : ℝ := ∫ φ in angles, weight d φ * cos φ ^ (2*i+2)

lemma theta_two (i : ℕ) : theta 2 i = π/2 * planar (i+1) := by
  rw [theta,angles,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by positivity : 0 ≤ π/2)]
  simp only [weight,ite_true,one_mul]
  exact integral_planar (i+1)

lemma theta_three (i : ℕ) : theta 3 i = 1 / (2*(i:ℝ)+3) := by
  let F (φ : ℝ) := -(cos φ ^ (2*i+3)) / (2*(i:ℝ)+3)
  have hd (φ : ℝ) : HasDerivAt F (weight 3 φ * cos φ ^ (2*i+2)) φ := by
    unfold F
    convert (((hasDerivAt_cos φ).pow (2*i+3)).neg.div_const (2*(i:ℝ)+3)) using 1
    simp only [weight,show (3:ℕ) ≠ 2 by decide,ite_false]
    push_cast
    field_simp
  have hi : IntervalIntegrable (fun φ => weight 3 φ * cos φ ^ (2*i+2)) volume 0 (π/2) :=
    ((weight_continuous 3).mul (continuous_cos.pow _)).intervalIntegrable _ _
  rw [theta,angles,integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by positivity : 0 ≤ π/2),intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hd φ) hi]
  simp [F,neg_div]

lemma radial_moment (ha : 0 ≤ a) (n : ℕ) :
    (∫ r in Icc (0:ℝ) 1, r ^ a * r ^ n) = 1 / (a+n+1) := by
  have he : (∫ r in Icc (0:ℝ) 1, r ^ a * r ^ n) =
      ∫ r in Icc (0:ℝ) 1, r ^ (a+(n:ℝ)) := by
    rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only
    rw [rpow_add hr.1, rpow_natCast]
  rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (.inl (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1:ℝ) < a+n)),
    one_rpow, zero_rpow (by positivity : a+(n:ℝ)+1 ≠ 0),sub_zero]

#print axioms theta_two
#print axioms theta_three
#print axioms radial_moment

end NonLocalLib.Application.N9.LocalLimit.WeakKernels
