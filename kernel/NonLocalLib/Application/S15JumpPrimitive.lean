module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S15 · Sign forcing on the periodic interval

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), §4.4, Figure 2, p. 622.
https://doi.org/10.1093/imanum/dry011

These calculations examine an explicit truncation by positive odd sine
frequencies. Write t = x − π, so that the jump occurs at zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15.FourierJump
open MeasureTheory Set Real Filter Topology

variable {N : ℕ} {δ C r t : ℝ}

def forcing (t : ℝ) : ℝ := if 0 < sin t then 1 else if sin t < 0 then -1 else 0

lemma forcing_bound (t : ℝ) : |forcing t| ≤ 1 := by
  unfold forcing
  split
  · norm_num
  · split <;> norm_num

lemma forcing_right {t : ℝ} (h : t ∈ Ioo 0 π) : forcing t = 1 :=
  ite_eq_left (sin_pos_of_mem_Ioo h)

lemma forcing_left {t : ℝ} (h : t ∈ Ioo (-π) 0) : forcing t = -1 := by
  have hn : sin t < 0 := by
    have hp := sin_pos_of_mem_Ioo (show -t ∈ Ioo 0 π from
      ⟨neg_pos.mpr h.2,neg_lt.mpr h.1⟩)
    rwa [sin_neg,neg_pos] at hp
  simp [forcing,hn,not_lt.mpr hn.le]

lemma forcing_periodic : Function.Periodic forcing (2*π) := by
  intro x
  simp [forcing]

def den (t r : ℝ) := ((r-cos t)^2 + sin t^2) * ((r+cos t)^2 + sin t^2)
def kernel (t r : ℝ) := sin t * (1+r^2) / den t r
def primitive (t r : ℝ) :=
  (arctan ((r-cos t)/sin t) + arctan ((r+cos t)/sin t))/2

lemma den_pos (ht : sin t ≠ 0) (r : ℝ) : 0 < den t r := by
  unfold den
  exact mul_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ht))
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ht))

lemma den_formula (t r : ℝ) : den t r = 1 - 2 * r^2 * cos (2*t) + r^4 := by
  rw [den,cos_two_mul, sin_sq]
  ring

lemma kernel_continuous (ht : sin t ≠ 0) : Continuous (kernel t) :=
  (continuous_const.mul (continuous_const.add (continuous_id.pow 2))).div
    (by unfold den; fun_prop) (fun r => (den_pos ht r).ne')

lemma atan_shift (ht : sin t ≠ 0) (c r : ℝ) :
    HasDerivAt (fun x => arctan ((x+c)/sin t)) (sin t / ((r+c)^2 + sin t^2)) r := by
  convert (((hasDerivAt_id' r).add_const c).div_const (sin t)).arctan using 1
  field_simp
  ring

lemma primitive_deriv (ht : sin t ≠ 0) (r : ℝ) :
    HasDerivAt (primitive t) (kernel t r) r := by
  have hd := ((atan_shift ht (-cos t) r).add (atan_shift ht (cos t) r)).div_const 2
  simp only [← sub_eq_add_neg] at hd
  convert hd using 1
  · rfl
  have hm := add_pos_of_nonneg_of_pos (sq_nonneg (r-cos t)) (sq_pos_of_ne_zero ht)
  have hp := add_pos_of_nonneg_of_pos (sq_nonneg (r+cos t)) (sq_pos_of_ne_zero ht)
  unfold kernel den
  field_simp
  rw [sin_sq]
  ring

lemma primitive_end (ht : sin t ≠ 0) :
    primitive t 1 - primitive t 0 = π/4 * forcing t := by
  have hc : 0 < 1 - cos t := by
    nlinarith [sin_sq_add_cos_sq t, sq_pos_of_ne_zero ht]
  have hi : (1+cos t) / sin t = ((1-cos t) / sin t)⁻¹ := by
    rw [inv_div]
    field_simp
    nlinarith [sin_sq_add_cos_sq t]
  simp only [primitive,zero_sub,zero_add,neg_div,arctan_neg,hi]
  rcases lt_or_gt_of_ne ht with hn|hp
  · rw [arctan_inv_of_neg (div_neg_of_pos_of_neg hc hn)]
    simp only [forcing,not_lt.mpr hn.le,hn,ite_false,ite_true]
    ring
  · rw [arctan_inv_of_pos (div_pos hc hp)]
    simp only [forcing,hp,ite_true]
    ring

lemma kernel_integral (ht : sin t ≠ 0) :
    (∫ r in Icc (0:ℝ) 1, kernel t r) = π/4 * forcing t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => primitive_deriv ht r)
      ((kernel_continuous ht).intervalIntegrable _ _), primitive_end ht]

lemma kernel_abs (ht : sin t ≠ 0) :
    (∫ r in Icc (0:ℝ) 1, |kernel t r|) = π/4 := by
  rcases lt_or_gt_of_ne ht with hn|hp
  · have hk (r) : |kernel t r| = -kernel t r :=
      abs_of_neg (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (by positivity)) (den_pos ht _))
    simp only [hk,integral_neg,kernel_integral ht,forcing,not_lt.mpr hn.le,hn,ite_false,ite_true]
    ring
  · have hk (r) : |kernel t r| = kernel t r :=
      abs_of_pos (div_pos (mul_pos hp (by positivity)) (den_pos ht _))
    simp only [hk,kernel_integral ht,forcing,hp,ite_true,mul_one]

#print axioms kernel_integral
#print axioms kernel_abs

end NonLocalLib.Application.S15.FourierJump
