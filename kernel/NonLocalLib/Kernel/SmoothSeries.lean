module

public import NonLocalLib.Kernel.Synthesis
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Termwise differentiation and smooth periodic representatives

Absolute summability with every polynomial weight controls all the
derivatives of the Fourier series. The theorem is about the actual
periodic function on the real line, not only the coefficients.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FourierWeight

open Real Filter
open scoped ContDiff
attribute [local instance] NonLocalLib.Kernel.FourierWeight.period

def differentiated (a : ℤ → ℂ) (n : ℤ) := Complex.I * (n:ℂ) * a n

def lift (a : ℤ → ℂ) (x : ℝ) := series a (x : Circle)

theorem derivative (a : ℤ → ℂ) (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => term a n (y : Circle)) (term (differentiated a) n (x : Circle)) x := by
  have h := (AddCircle.hasDerivAt_fourier (2 * π) n x).mul_const (a n)
  unfold term differentiated
  convert h using 1
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp

variable {a : ℤ → ℂ}

theorem derivative_summable {k : ℕ} (ha : Absolute (k+1) a) :
    Absolute k (differentiated a) := by
  unfold Absolute
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (pos n).le _) (norm_nonneg _)) ?_ ha
  intro n
  rw [differentiated,norm_mul,norm_mul,Complex.norm_I,one_mul,pow_succ,mul_assoc]
  have e : ‖(n:ℂ)‖ = |(n:ℝ)| := by
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  rw [e]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (pow_nonneg (pos n).le k)

theorem termwise (ha : Absolute 1 a) (x : ℝ) :
    HasDerivAt (lift a) (lift (differentiated a) x) x := by
  have h0 : Summable fun n => term a n ((0:ℝ) : Circle) :=
    (absolute_series ha.norm _).of_norm
  exact hasDerivAt_tsum (g := fun n (y : ℝ) => term a n (y : Circle))
    (g' := fun n (y : ℝ) => term (differentiated a) n (y : Circle))
    (derivative_summable (k := 0) ha).norm (derivative a) (fun n _ => (term_norm _ n _).le) h0 x

theorem smooth (ha : ∀ k, Absolute k a) : ContDiff ℝ ∞ (lift a) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing a with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (series_continuous (ha 0).norm).comp (AddCircle.continuous_mk' _)
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    have he : deriv (lift a) = lift (differentiated a) := funext fun x => (termwise (ha 1) x).deriv
    refine ⟨fun x => (termwise (ha 1) x).differentiableAt,by simp,?_⟩
    rw [he]
    exact ih (fun n => derivative_summable (ha (n+1)))

end NonLocalLib.Kernel.FourierWeight
