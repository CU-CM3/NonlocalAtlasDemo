module

public import NonLocalLib.Kernel.PowerProfile
public import NonLocalLib.Kernel.FourierWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Periodic inverses for singular power profiles
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PowerProfile

open Real Symbol FourierWeight
variable {α δ s : ℝ} {a f : ℤ → ℂ}

def Modes (α δ : ℝ) (a f : ℤ → ℂ) :=
  ∀ n : ℤ, n ≠ 0 → (eigen (density α) δ n : ℂ) * a n = f n

theorem estimate (ha : 0 < α) (ha' : α < 3) (hd : 0 < δ) (eq : Modes α δ a f)
    (n : ℤ) (hn : n ≠ 0) :
    weight n ^ gain α * ‖a n‖ ≤ inverseConstant α δ * ‖f n‖ := by
  have ne : (n:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have he := ((normalized ha').eigen_pos (decreasing ha ha') hd ne).ne'
  have h : a n = ((1 / eigen (density α) δ n : ℝ) : ℂ) * f n := by
    rw [← eq n hn,Complex.ofReal_div,Complex.ofReal_one,one_div,← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr he),one_mul]
  have hh := one n
  rw [frequency hn] at hh
  rw [frequency hn,h,norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (bound ha ha' hd hh) (norm_nonneg _)

theorem regularity (ha : 0 < α) (ha' : α < 3) (hd : 0 < δ)
    (hf : Sobolev s f) (eq : Modes α δ a f) :
    Sobolev (s + gain α) a :=
  multiplier hf (estimate ha ha' hd eq)

theorem absolute_of_half (ha : 3/2 < α) (ha' : α < 3) (hd : 0 < δ)
    (hf : Sobolev 0 f) (eq : Modes α δ a f) : Absolute 0 a := by
  apply absolute (regularity (by linarith : 0 < α) ha' hd hf eq)
  unfold gain
  linarith only [ha,le_max_right (0:ℝ) (α-1)]

theorem fullDerivative (ha : 2 ≤ α) (ha' : α < 3) (hd : 0 < δ)
    (eq : Modes α δ a f) (n : ℤ) (hn : n ≠ 0) :
    weight n * ‖a n‖ ≤ inverseConstant α δ * ‖f n‖ := by
  apply le_trans _ (estimate (by linarith : 0 < α) ha' hd eq n hn)
  have hg : 1 ≤ gain α := (by linarith : 1 ≤ α-1).trans (le_max_right _ _)
  have hw := rpow_le_rpow_of_exponent_le (one n) hg
  rw [rpow_one] at hw
  exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)

end NonLocalLib.Kernel.PowerProfile
