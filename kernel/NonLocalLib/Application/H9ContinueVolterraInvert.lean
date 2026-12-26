module

public import NonLocalLib.Application.H9ContinueVolterraScalar
public import NonLocalLib.Application.H9ContinueVolterraTranslate
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Inversion of fractional powers with the contour normalization
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

open scoped FourierTransform

theorem bromwich_scalar (δ t : ℝ) (F : ℂ → ℂ) :
    bromwich δ t F =
      ((↑(2*Real.pi : ℝ):ℂ)⁻¹) * ∫ y, exponential t F (line δ y) := by
  rw [bromwich,integral_smul,smul_eq_mul,smul_eq_mul,← mul_assoc]
  congr 1
  rw [normalization,← ofReal_ofNat (n := 2),← ofReal_mul,one_div,mul_inv,
    mul_assoc,inv_mul_cancel₀ I_ne_zero,mul_one]

theorem scalar_inverse_formula (hp : 0 < p) (hd : 0 < δ) (t : ℝ) :
    𝓕⁻ (𝓕 (damped p δ)) t = exp (-((δ:ℂ)*t)) * bromwich δ t (scalarMode p) := by
  let G := fun y => exponential t (scalarMode p) (line δ y)
  have he (x : ℝ) : exp (↑(-2 * Real.pi * x * -t) * I) • 𝓕 (damped p δ) x =
      exp (-((δ:ℂ)*t)) * G (2 * Real.pi * x) := by
    rw [gamma_fourier hp hd,smul_eq_mul]
    unfold G exponential
    rw [smul_eq_mul,← mul_assoc,← exp_add]
    congr 2
    unfold line
    push_cast
    ring
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left G,
    abs_of_pos (show (0:ℝ) < (2*Real.pi)⁻¹ by positivity),Complex.real_smul,ofReal_inv,
    bromwich_scalar]

theorem scalar_inverse (h : Stable k α cfl β θ) (hp : 1 < p) (hd : 0 < δ) (t : ℝ) :
    bromwich δ t (scalarMode p) = gammaWeight p t := by
  rcases le_or_gt t 0 with ht|ht
  · rw [(scalar_decay h hp).causal hd ht,gamma_causal p ht]
  have hi := damped_integrable (zero_lt_one.trans hp) (by simpa using hd : 0 < (δ:ℂ).re)
  have hc : ContinuousAt (damped p δ) t := by
    unfold damped
    exact ContinuousAt.mul (by fun_prop) (gamma_cont_pos p ht)
  have hf := hi.fourierInv_fourier_eq (gamma_fourier_integrable h hp hd) hc
  rw [scalar_inverse_formula (zero_lt_one.trans hp) hd,damped] at hf
  exact mul_left_cancel₀ (exp_ne_zero _) hf

#print axioms scalar_inverse

end NonLocalLib.Application.H9Continue
