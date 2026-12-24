module

public import NonLocalLib.Kernel.RampScales
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform lower bound for arbitrary measurable lifts of a shrinking ramp
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace NonLocalLib.Kernel.PhaseChain

/-- The coefficient in the lower bound for the squared seminorm. -/
def rate : ℝ := (1 + 3 * Real.exp 1)⁻¹ * (π^2/2 * (1 - 2 / Real.exp 1))

theorem rate_pos : 0 < rate := by
  have hp := sub_pos.mpr ((div_lt_one (Real.exp_pos 1)).mpr two_lt_exp)
  unfold rate
  positivity

variable {ε : ℝ} {f g : ℝ → ℝ}

/-- Uniform lower bound before taking a square root. -/
theorem energy_lower (hε : ε ∈ Ioc 0 1) (hf : Measurable f) (hl : Lift (width ε) f) :
    ENNReal.ofReal (rate / ε) ≤ energy ε f := by
  obtain ⟨N, hn, hsize, hpow⟩ := subdivision hε
  have hw : 0 < width ε := Real.exp_pos _
  have h := compare_scales hw (width_small hε) hε.1 hn hsize hf hl
  have hup : (2 * width ε) ^ ε ≤ 2 / Real.exp 1 := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hw.le, width_power hε.1, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hε.2)
      (by positivity)
  let K := 1 + 3 * Real.exp 1
  have hK : 0 < K := by unfold K; positivity
  have hfac : 1 + ENNReal.ofReal ((N:ℝ)^ε) ≤ ENNReal.ofReal K := by
    unfold K
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    exact add_le_add_right (ENNReal.ofReal_le_ofReal hpow) 1
  have hbase : ENNReal.ofReal (π^2/2 * ((1 - 2 / Real.exp 1) / ε)) ≤
      ENNReal.ofReal K * energy ε f := by
    refine le_trans (b := ENNReal.ofReal (π^2/2 * ((1 - (2*width ε)^ε) / ε))) ?_
      (h.trans (mul_le_mul_left hfac _))
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_sub_left hup 1) hε.1.le) (by positivity))
  have hfinal := mul_le_mul_right hbase (ENNReal.ofReal K⁻¹)
  rw [← mul_assoc (ENNReal.ofReal K⁻¹) (ENNReal.ofReal K),
    ← ENNReal.ofReal_mul (q := K) (inv_nonneg.mpr hK.le), inv_mul_cancel₀ hK.ne',
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hK.le)] at hfinal
  rw [show rate / ε = K⁻¹ * (π^2/2 * ((1 - 2 / Real.exp 1) / ε)) by unfold rate K; ring]
  exact hfinal

/-- Energy ignores changes on a null set inside the interval and all exterior values. -/
theorem energy_congr (ε : ℝ) (h : f =ᵐ[volume.restrict domain] g) :
    energy ε f = energy ε g := by
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  apply lintegral_congr_ae
  filter_upwards [h] with y hy
  rw [hx, hy]

/-- The seminorm is extended-valued, without any finite-energy assumption. -/
def seminorm (ε : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ := energy ε f ^ (1/2:ℝ)

/-- Representatives are required only on the open interval and the lift identity
may fail on a null set. -/
theorem seminorm_lower (hε : ε ∈ Ioc 0 1) (hf : AEMeasurable f (volume.restrict domain))
    (hl : ∀ᵐ x ∂volume.restrict domain, agrees (width ε) f x) :
    ENNReal.ofReal (rate ^ (1/2:ℝ) * ε ^ (-(1/2:ℝ))) ≤ seminorm ε f := by
  have hmk : Lift (width ε) (hf.mk f) := by
    apply (ae_restrict_iff' (show MeasurableSet domain from measurableSet_Ioo)).mp
    filter_upwards [hl, hf.ae_eq_mk] with x hx he
    rwa [agrees, ← he]
  have hh := ENNReal.rpow_le_rpow
    (energy_lower hε hf.measurable_mk hmk) (by norm_num : (0:ℝ) ≤ 1/2)
  rw [ENNReal.ofReal_rpow_of_pos (div_pos rate_pos hε.1), Real.div_rpow rate_pos.le hε.1.le,
    div_eq_mul_inv, ← Real.rpow_neg hε.1.le, ← energy_congr ε hf.ae_eq_mk] at hh
  exact hh

end NonLocalLib.Kernel.PhaseChain
