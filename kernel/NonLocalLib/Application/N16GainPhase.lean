module

public import NonLocalLib.Application.N16Regularity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · The phase of an inward translation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}


def delta (t : ℝ) : ℂ := 1 - (fourierChar t : ℂ)

theorem delta_two (t : ℝ) : ‖delta t‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,Circle.norm_coe]
  norm_num

theorem delta_linear (t : ℝ) : ‖delta t‖ ≤ 2*π*|t| := by
  rw [delta,norm_sub_rev,Real.fourierChar_apply,mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]

theorem delta_sq (t : ℝ) : ‖delta t‖^2 = 2*(delta t).re := by
  let z : ℂ := fourierChar t
  have hn : z.re^2 + z.im^2 = 1 := by
    have hz : ‖z‖ = 1 := Circle.norm_coe _
    rw [← one_pow 2,← hz,Complex.sq_norm,Complex.normSq_apply]
    ring
  change ‖(1:ℂ)-z‖^2 = 2*((1:ℂ)-z).re
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  nlinarith only [hn]

theorem delta_nn (t : ℝ) : 0 ≤ (delta t).re := by
  linarith only [delta_sq t,sq_nonneg ‖delta t‖]

theorem delta_double (t : ℝ) : 2*delta (t/2) = delta t + delta (t/2)^2 := by
  have he : (fourierChar t : ℂ) = (fourierChar (t/2) : ℂ)^2 := by
    conv_lhs => rw [← add_halves t]
    rw [AddChar.map_add_eq_mul,Circle.coe_mul,sq]
  unfold delta
  rw [he]
  ring

theorem delta_lower (h : 1/4 ≤ |t|) (h' : |t| ≤ 1/2) : 1 ≤ (delta t).re := by
  have hc : Real.cos (2*π*|t|) ≤ 0 := by
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · nlinarith only [mul_le_mul_of_nonneg_left h pi_pos.le]
    · nlinarith only [mul_le_mul_of_nonneg_left h' pi_pos.le,pi_pos]
  rw [← abs_of_pos (show 0 < 2*π by positivity),← abs_mul,Real.cos_abs] at hc
  rw [delta,Complex.sub_re,Complex.one_re,Real.fourierChar_apply,Complex.exp_mul_I,
    Complex.add_re,Complex.mul_I_re,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.ofReal_re,
    Complex.ofReal_im]
  linarith

end NonLocalLib.Application.N16.Gain
