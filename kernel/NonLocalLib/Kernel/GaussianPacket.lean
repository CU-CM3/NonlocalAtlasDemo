module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Normalized Gaussian densities at arbitrary real scales

The Fourier variable in this module is measured in cycles.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.GaussianPacket

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Real Module
open scoped FourierTransform

def base (x : ℝ) := exp (-π * x ^ 2)
def spread (r x : ℝ) := r⁻¹ * base (r⁻¹ * x)

theorem base_integrable : Integrable base := integrable_exp_neg_mul_sq pi_pos

theorem base_mass : (∫ x, base x) = 1 := by
  unfold base
  rw [integral_gaussian,div_self pi_pos.ne',sqrt_one]

theorem base_fourier (ξ : ℝ) :
    𝓕 (fun x => (base x : ℂ)) ξ = (base ξ : ℂ) := by
  have ht := congrFun (fourier_gaussian_pi (b:=(1:ℂ)) (by simp)) ξ
  simpa [base,Complex.ofReal_exp] using ht

theorem spread_integrable {r : ℝ} (hr : 0 < r) : Integrable (spread r) :=
  ((integrable_comp_mul_left_iff base (inv_ne_zero hr.ne')).mpr base_integrable).const_mul _

theorem spread_mass {r : ℝ} (hr : 0 < r) : (∫ x, spread r x) = 1 := by
  unfold spread
  rw [integral_const_mul]
  have he := Measure.integral_comp_inv_smul_of_nonneg volume base hr.le
  rw [Module.finrank_self,pow_one,base_mass,smul_eq_mul,mul_one] at he
  exact (congrArg (r⁻¹ * ·) he).trans (inv_mul_cancel₀ hr.ne')

theorem spread_fourier {r : ℝ} (hr : 0 < r) (ξ : ℝ) :
    𝓕 (fun x => (spread r x : ℂ)) ξ = (base (r*ξ) : ℂ) := by
  rw [← base_fourier,Real.fourier_eq,Real.fourier_eq]
  rw [← inv_smul_smul₀ hr.ne'
    (∫ x, Real.fourierChar (-⟪x,r*ξ⟫) • (base x : ℂ))]
  have he := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x : ℝ => Real.fourierChar (-⟪x,r*ξ⟫) • (base x : ℂ)) hr.le
  rw [Module.finrank_self,pow_one] at he
  rw [← he,← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  have hy : ⟪r⁻¹ • x,r*ξ⟫ = ⟪x,ξ⟫ := by
    rw [← smul_eq_mul r ξ,real_inner_smul_left,real_inner_smul_right,inv_mul_cancel_left₀ hr.ne']
  rw [hy,smul_comm (r⁻¹:ℝ),spread,Complex.ofReal_mul]
  rfl

end NonLocalLib.Kernel.GaussianPacket
