module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear level decay and absorption across nested scales

Use a geometric barrier in the forward superlinear iteration and
a telescoping estimate in a backward, linearly damped iteration.
The two smallness conditions are kept explicit.
-/

public section
namespace NonLocalLib.Kernel.LevelIteration
open Filter Topology Real

variable {Y : ℕ → ℝ} {A C b q β : ℝ}

/-- A level estimate with superlinear gain β. The barrier
A q^n closes because b q^β ≤ 1 and C A^β ≤ q. -/
theorem superlinear (ha : 0 ≤ A) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hq : 0 < q) (hq1 : q < 1) (hg : 0 < β)
    (gain : b * q^β ≤ 1) (small : C * A^β ≤ q)
    (hn : ∀ n, 0 ≤ Y n) (h0 : Y 0 ≤ A)
    (hstep : ∀ n, Y (n+1) ≤ C * b^n * Y n * (Y n)^β) :
    (∀ n, Y n ≤ A * q^n) ∧ Tendsto Y atTop (𝓝 0) := by
  have bound (n : ℕ) : Y n ≤ A * q^n := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have h : (q^n)^β = (q^β)^n := by
        rw [← rpow_natCast_mul hq.le, mul_comm, rpow_mul_natCast hq.le]
      calc
        _ ≤ C * b^n * Y n * (Y n)^β := hstep n
        _ ≤ C * b^n * (A * q^n) * (A * q^n)^β :=
          mul_le_mul (mul_le_mul_of_nonneg_left ih (by positivity))
            (rpow_le_rpow (hn _) ih hg.le) (rpow_nonneg (hn _) _) (by positivity)
        _ = C * A^β * (b * q^β)^n * (A * q^n) := by
          rw [mul_rpow ha (pow_nonneg hq.le _), h, mul_pow]
          ring
        _ ≤ q * 1 * (A * q^n) := by
          have hnq : 0 ≤ b * q^β := by positivity
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul small (pow_le_one₀ hnq gain) (pow_nonneg hnq _) hq.le) (by positivity)
        _ = A * q^(n+1) := by ring
  refine ⟨bound, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hn bound⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul A

/-- An iteration over nested domains. Multiplying the nth estimate
by q^n turns a cost C b^n into a summable error when qb < 1. -/
theorem absorb {M : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hq : 0 ≤ q) (hq1 : q < 1) (hg : q*b < 1)
    (bound : ∀ n, Y n ≤ M)
    (step : ∀ n, Y n ≤ q * Y (n+1) + C * b^n) :
    Y 0 ≤ C / (1-q*b) := by
  let D := C / (1-q*b)
  have hd : 0 ≤ D := div_nonneg hc (sub_pos.mpr hg).le
  have hmul : D * (1-q*b) = C := div_mul_cancel₀ _ (sub_pos.mpr hg).ne'
  have h (n : ℕ) : Y 0 ≤ q^n * Y n + D * (1-(q*b)^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h' := mul_le_mul_of_nonneg_left (step n) (pow_nonneg hq n)
      have e := congrArg (fun x : ℝ => x * (q*b)^n) hmul
      simp only [mul_pow] at ih e ⊢
      rw [pow_succ, pow_succ]
      linarith
  have hz := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const M).add_const D
  rw [zero_mul, zero_add] at hz
  apply ge_of_tendsto hz
  refine Eventually.of_forall fun n => (h n).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (bound _) (pow_nonneg hq _))
    (mul_le_of_le_one_right hd (sub_le_self _ (pow_nonneg (mul_nonneg hq hb) _)))

end NonLocalLib.Kernel.LevelIteration
