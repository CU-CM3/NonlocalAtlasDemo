module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# High-moment iteration with a geometrically increasing exponent

For a positive norm U_n write L_n = log U_n. Multiplying by the
current exponent p_n removes the variable powers from the estimate.
A loss growing geometrically per step costs an affine correction to
p_n L_n. This form allows a negative as well as a positive offset B.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.MomentGrowth
open Filter Topology

def exponent (A B s : ℝ) (n : ℕ) : ℝ := A * s^n - B

variable {A B s L₀ J D : ℝ} {L : ℕ → ℝ}

/-- If the step loss is D(s−1)(n+1) + M, set
J = (M + sD)/(s−1). The weighted logarithm plus the affine correction
grows at most by a factor s per step. -/
theorem iterate (hs : 1 < s)
    (step : ∀ n, exponent A B s (n+1) * L (n+1) ≤
      s * (exponent A B s n * L n) + D * (s-1) * (n+1 : ℝ) + ((s-1)*J - s*D)) :
    ∀ n, exponent A B s n * L n + (J + D * n) ≤
      s^n * ((A-B) * L 0 + J) := by
  intro n
  induction n with
  | zero => simp [exponent]
  | succ n ih =>
    rw [pow_succ', mul_assoc, Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hs.le))
    linarith only [step n]

/-- A bound on the logarithm of the limiting norm. No growth rate
assumption on L_n is needed beyond its convergence. -/
theorem terminal (hs : 1 < s) (hd : 0 ≤ D)
    (hlim : Tendsto L atTop (𝓝 L₀))
    (step : ∀ n, exponent A B s (n+1) * L (n+1) ≤
      s * (exponent A B s n * L n) + D * (s-1) * (n+1 : ℝ) + ((s-1)*J - s*D)) :
    A * L₀ ≤ (A-B) * L 0 + J := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hs0.le)
    (inv_lt_one_of_one_lt₀ hs)
  have ht := ((tendsto_const_nhds (x := A) |>.sub (hz.const_mul B)).mul hlim).add (hz.const_mul J)
  rw [mul_zero, sub_zero, mul_zero, add_zero] at ht
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  have h := iterate hs step n
  have hn := mul_nonneg hd (Nat.cast_nonneg (α := ℝ) n)
  have he : exponent A B s n * L n + J ≤ s^n * ((A-B) * L 0 + J) :=
    (add_le_add_right (le_add_of_nonneg_right hn) _).trans h
  rw [inv_pow]
  have hp := pow_pos hs0 n
  apply le_of_mul_le_mul_left _ hp
  unfold exponent at he
  convert he using 1
  field_simp

end NonLocalLib.Kernel.MomentGrowth
