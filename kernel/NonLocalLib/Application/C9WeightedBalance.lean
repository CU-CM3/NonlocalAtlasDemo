module

public import NonLocalLib.Application.C9WeightedMajor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancing the powers for the two Schur estimates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Weighted
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c d C t r : ℝ}
local notation "X" => Space n

open C9.Embedding Scale Rotation
open Dirichlet hiding far
open C10.Inversion (area)
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


def balanced (s b : ℝ) (x y : X) := ‖x‖^(b-s) * row s b x y

theorem bal_nn (s b : ℝ) (x y : X) : 0 ≤ balanced s b x y :=
  mul_nonneg (by positivity) (row_nn _ _ _ _)

theorem bal_meas (s b : ℝ) :
    Measurable (Function.uncurry (balanced (n:=n) s b)) := by
  unfold Function.uncurry balanced row raw weight
  fun_prop

variable [NeZero n]

theorem outside (z : X) : ∀ᵐ x ∂volume, x ≠ z := by
  rw [ae_iff]
  simp

theorem bal_int (hs : 0 < s) (hb : s < b) (hn : b < n) {x : X} (hx : x ≠ 0) :
    Integrable (balanced s b x) ∧ (∫ y, balanced s b x y) ≤ schur n s b := by
  obtain ⟨hi,he⟩ := row_mass hs hb hn hx
  refine ⟨hi.const_mul _,?_⟩
  unfold balanced
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ ‖x‖^(b-s) by positivity)).trans_eq (by
    rw [mul_left_comm,← Real.rpow_add (norm_pos_iff.mpr hx),
      show b-s+(s-b) = 0 by ring,Real.rpow_zero,mul_one])

def offset (s b r : ℝ) := s+b*(r-1)

theorem choice (hr : 1 < r) (hsub : s*r < n) :
    s < n/r ∧ n/r < n ∧ s < offset s (n/r) r ∧ offset s (n/r) r < n := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hp := one_pos.trans hr
  have hh := (lt_div_iff₀ hp).mpr hsub
  have he : offset s (n/r) r = s + n - n/r := by
    unfold offset
    rw [mul_sub,div_mul_cancel₀ _ hp.ne',mul_one,← add_sub_assoc]
  rw [he]
  have hh' := div_lt_self hn hr
  exact ⟨hh,hh',by linarith,by linarith⟩

end NonLocalLib.Application.C9.Weighted
