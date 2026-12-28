module

public import NonLocalLib.Application.H3FifthFrequency
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Frequency-wise kinetic equation and the normalization constant
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}


def laplace (s : ℝ) (u : ℝ → ℂ) :=
  ∫ t in Ioi (0:ℝ), (exp (-s*t) : ℂ) * u t

def origin (β t : ℝ) := t^(-β) / Real.Gamma (1-β)

theorem origin_transform (hb : β < 1) (hs : 0 < s) :
    (∫ t in Ioi (0:ℝ), exp (-s*t)*origin β t) = s^(β-1) := by
  have h₁ := sub_pos.mpr hb
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi h₁ hs
  rw [show 1-β-1 = -β by ring,one_div,Real.inv_rpow hs.le,← Real.rpow_neg hs.le,
    neg_sub] at he
  have hv : (fun t => exp (-s*t)*origin β t) =
      (fun t => (t^(-β)*exp (-(s*t)))/Real.Gamma (1-β)) := by
    funext t
    rw [origin,neg_mul,← mul_div_assoc,mul_comm (exp _)]
  rw [hv,integral_div,he,mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos h₁).ne']

theorem Stable.amplitude_laplace (h : Stable g β κ) (hs : 0 < s) (hz : 0 ≤ z.re) :
    laplace s (amplitude g β z) =
      ((κ*s^(β-1) : ℝ) : ℂ)/(((κ*s^β:ℝ):ℂ)+z) := by
  have hi := h.mode_integrable hs hz
  have hp := mul_pos h.scale (Real.rpow_pos_of_pos hs β)
  have hn : (-(((κ*s^β:ℝ):ℂ)+z)).re < 0 := by
    rw [Complex.neg_re,Complex.add_re,Complex.ofReal_re]
    linarith
  have h₁ (t : ℝ) : (exp (-s*t) : ℂ)*amplitude g β z t =
      ∫ y in Ioi (0:ℝ), mode g β s z t y := by
    rw [amplitude,← integral_const_mul]
    simp only [mode,Complex.ofReal_mul,mul_assoc]
  unfold laplace
  simp_rw [h₁]
  rw [integral_integral_swap hi]
  have he : (fun y => ∫ t in Ioi (0:ℝ), mode g β s z t y) =ᵐ[ray]
      (fun y => ((κ*s^(β-1):ℝ):ℂ)*Complex.exp (-(((κ*s^β:ℝ):ℂ)+z)*y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact h.mode_vertical hs hy z
  rw [integral_congr_ae he,integral_const_mul,integral_exp_mul_complex_Ioi hn]
  rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq,mul_one_div]

-- claim: H3-t5-1@1
/-- Journal pp. 636–637, equation (5.4) in the transformed variables.
For the scale κ in the stable Laplace exponent, the generator multiplier
is divided by κ. The proof on p. 637 takes κ = 1. The inhomogeneous term
is computed from the Gamma integral rather than postulated. -/
theorem Stable.transformed (h : Stable g β κ) (hs : 0 < s) (hz : 0 ≤ z.re) :
    let H := laplace s (amplitude g β z)
    ((s^β:ℝ):ℂ) * H =
      -(z/(κ:ℂ)) * H + ((∫ t in Ioi (0:ℝ), exp (-s*t)*origin β t : ℝ):ℂ) := by
  dsimp only
  have hp := mul_pos h.scale (Real.rpow_pos_of_pos hs β)
  have hn : ((κ*s^β:ℝ):ℂ)+z ≠ 0 := by
    intro he
    have hi := congrArg Complex.re he
    rw [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hi
    linarith
  have hk : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.scale.ne'
  rw [h.amplitude_laplace hs hz,origin_transform h.below hs]
  let H := ((κ*s^(β-1):ℝ):ℂ) / (((κ*s^β:ℝ):ℂ)+z)
  have hA : (((κ*s^β:ℝ):ℂ)+z)*H = ((κ*s^(β-1):ℝ):ℂ) :=
    mul_div_cancel₀ _ hn
  rw [Complex.ofReal_mul,Complex.ofReal_mul κ (s^(β-1))] at hA
  apply mul_left_cancel₀ hk
  change (κ:ℂ)*(((s^β:ℝ):ℂ)*H) = (κ:ℂ)*(-(z/(κ:ℂ))*H + ((s^(β-1):ℝ):ℂ))
  rw [mul_add,mul_comm (κ:ℂ) (-_ * H),mul_assoc,neg_mul,div_mul_eq_mul_div,
    ← mul_assoc z H,mul_div_cancel_right₀ _ hk,
    ← hA]
  ring

namespace Stable
#print axioms transformed
end Stable

end Kinetic

end NonLocalLib.Application.H3Fifth
