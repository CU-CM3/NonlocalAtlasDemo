module

public import NonLocalLib.Application.C9DirichletReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The section 2 Bessel multiplier and the normalized fractional gradient
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n


def mask (s : ℝ) (ξ : X) := (1+freqSq ξ)^(-(s/2))

def bessel (s : ℝ) (ξ : X) : ℂ := mask s ξ

def order (s : ℝ) (ξ : X) := (2*π*‖ξ‖)^s

def entry (s : ℝ) (j : Fin n) (ξ : X) := derivSymbol s ξ j * bessel s ξ

theorem mask_pos (s : ℝ) (ξ : X) : 0 < mask s ξ := by
  unfold mask freqSq
  positivity

theorem mask_sq (s : ℝ) (ξ : X) : mask s ξ ^ 2 = ((1+freqSq ξ)^s)⁻¹ := by
  have h : 0 < 1+freqSq ξ := by unfold freqSq;positivity
  rw [mask,← Real.rpow_mul_natCast h.le]
  norm_num
  rw [Real.rpow_neg h.le]

theorem order_sq (s : ℝ) (ξ : X) : order s ξ ^ 2 = freqSq ξ ^ s := by
  have h : 0 ≤ 2*π*‖ξ‖ := by positivity
  rw [order,freqSq,← Real.rpow_natCast_mul h,← Real.rpow_mul_natCast h,mul_comm s]

theorem order_mask (hs : 0 ≤ s) (ξ : X) : order s ξ * mask s ξ ≤ 1 := by
  have h : 0 ≤ freqSq ξ := sq_nonneg _
  have he : (order s ξ*mask s ξ)^2 ≤ 1 := by
    rw [mul_pow,order_sq,mask_sq,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr
      (Real.rpow_le_rpow h (le_add_of_nonneg_left zero_le_one) hs)
  nlinarith only [he]

theorem bessel_symbol (hs : 0 ≤ s) : Symbol (bessel (n := n) s) where
  nonneg := zero_le_one
  measurable := by unfold bessel mask freqSq;fun_prop
  le ξ := by
    rw [bessel,Complex.norm_real,Real.norm_of_nonneg (mask_pos s _).le]
    exact rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
      (by linarith)
  symmetry ξ := by simp [bessel,mask,freqSq]

theorem unit_le (ξ : X) (j : Fin n) : |unitCoord ξ j| ≤ 1 := by
  by_cases he : ξ = 0
  · simp [he,unitCoord]
  rw [unitCoord,abs_div,abs_of_nonneg (norm_nonneg ξ)]
  exact (div_le_one (norm_pos_iff.mpr he)).mpr
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j)

theorem entry_symbol (hs : 0 ≤ s) (j : Fin n) : Symbol (entry s j) where
  nonneg := zero_le_one
  measurable := by unfold entry derivSymbol unitCoord bessel mask freqSq;fun_prop
  le ξ := by
    simp only [entry,derivSymbol,bessel,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
    change ‖order s ξ‖ * ‖unitCoord ξ j‖ * ‖mask s ξ‖ ≤ 1
    have hn : 0 ≤ order s ξ := by unfold order;positivity
    rw [Real.norm_of_nonneg hn,Real.norm_of_nonneg (mask_pos _ _).le,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hn (unit_le ξ j))
      (mask_pos _ _).le).trans (order_mask hs ξ)
  symmetry ξ := by simp [entry,derivSymbol,bessel,unitCoord,mask,freqSq,neg_div]

end NonLocalLib.Application.C9.Dirichlet
