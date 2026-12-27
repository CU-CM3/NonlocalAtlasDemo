module

public import NonLocalLib.Application.C9EmbeddingPieces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the radius by the input height in the subcritical regime
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Embedding
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Scale Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


variable [NeZero n]

def theta (n : ℕ) (s r : ℝ) := 1-s*r/n

def starP (n : ℕ) (s r : ℝ) := n*r / (n-s*r)

def cutoff (n : ℕ) (r t : ℝ) := t^(-r/(n:ℝ))

theorem theta_pos (h : s*r < n) : 0 < theta n s r := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  exact sub_pos.mpr ((div_lt_iff₀ hn).mpr (by simpa using h))

theorem star_eq (n : ℕ) [NeZero n] (s r : ℝ) : starP n s r = r / theta n s r := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [starP,theta,← div_self hn.ne',← sub_div,div_div_eq_mul_div,mul_comm]

theorem star_gt (hr : 1 < r) (hs : 0 < s) (h : s*r < n) : r < starP n s r := by
  have hp : 0 < r := by linarith
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [star_eq,lt_div_iff₀ (theta_pos h)]
  exact mul_lt_of_lt_one_right hp (sub_lt_self _ (by positivity))

omit [NeZero n] in
theorem expo_scale (h : r.HolderConjugate a) :
    expo n s a * a⁻¹ = s - n/r := by
  have he := (Real.holderConjugate_iff.mp h).2
  have h0 := exp_pos h.symm
  rw [expo,add_mul,mul_assoc,mul_inv_cancel₀ h0.ne',mul_one,div_eq_mul_inv,
    show a⁻¹ = 1-r⁻¹ by linarith]
  ring

omit [NeZero n] in
theorem expo_neg (h : r.HolderConjugate a) (hsub : s*r < n) :
    expo n s a < 0 := by
  have hp := exp_pos h.symm
  apply neg_of_mul_neg_left _ (inv_nonneg.mpr hp.le)
  rw [expo_scale h]
  exact sub_neg.mpr ((lt_div_iff₀ (exp_pos h)).mpr hsub)

omit [NeZero n] in
theorem near_scale (ht : 0 < t) :
    cutoff n r t ^ s = t^(theta n s r - 1) := by
  rw [cutoff,← Real.rpow_mul ht.le,theta]
  congr 1
  ring

theorem far_scale (ht : 0 < t) (h : r.HolderConjugate a) :
    cutoff n r t ^ (expo n s a * a⁻¹) = t^(theta n s r) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hp := exp_pos h
  rw [expo_scale h,cutoff,← Real.rpow_mul ht.le,theta]
  congr 1
  field_simp
  ring

end NonLocalLib.Application.C9.Embedding
