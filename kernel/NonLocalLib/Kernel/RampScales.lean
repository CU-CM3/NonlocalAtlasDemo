module

public import NonLocalLib.Kernel.RampEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration over the long and short scales of a phase chain

The same number of subdivisions works at every scale. The exact change of
variables costs N^ε after integration, which stays bounded for N of order 1/δ.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace NonLocalLib.Kernel.PhaseChain

variable {δ ε : ℝ} {N : ℕ} {f : ℝ → ℝ}

/-- Integrate over every crossing length between 2δ and 1. -/
theorem compare_scales (hδ : 0 < δ) (hsmall : 2*δ < 1) (hε : 0 < ε)
    (hn : 0 < N) (hN : 2 ≤ N * δ) (hf : Measurable f) (hl : Lift δ f) :
    ENNReal.ofReal (π^2/2 * ((1 - (2*δ)^ε) / ε)) ≤
      (1 + ENNReal.ofReal ((N:ℝ)^ε)) * energy ε f := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hp (H : ℝ) (hH : H ∈ Ioo (2*δ) 1) : 2 * (H / N) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hn']
    linarith [hH.2]
  have hpt := lintegral_mono_ae ((ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioo (a := 2*δ) (b := (1:ℝ)))).mono fun H hH =>
      weighted_lower hδ hH hn (hp H hH) hf hl ε)
  have hh := hpt.trans (setLIntegral_le_lintegral _ _)
  have hm := density_measurable ε hf
  have hg : Measurable (fun H : ℝ => ENNReal.ofReal (H ^ (ε-1))) := by fun_prop
  have hscale : Measurable (fun H : ℝ => density ε f (H / N)) :=
    hm.comp (measurable_id.div_const _)
  rw [lintegral_const_mul _ hg, lintegral_add_left hm,
    lintegral_const_mul _ hscale, dilation hm hn'] at hh
  have hpow : ENNReal.ofReal ((N:ℝ) ^ (ε-1)) * ENNReal.ofReal N =
      ENNReal.ofReal ((N:ℝ)^ε) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add_one hn'.ne', sub_add_cancel]
  rw [← mul_assoc (ENNReal.ofReal ((N:ℝ) ^ (ε-1))), hpow, ← one_add_mul] at hh
  have he : (∫⁻ H in Ioo (2*δ) 1, ENNReal.ofReal (H ^ (ε-1))) =
      ENNReal.ofReal ((1 - (2*δ)^ε) / ε) := by
    have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 2*δ) (b := 1)
      (by linarith : -1 < ε-1)).1
    have hn0 : 0 ≤ᵐ[volume.restrict (Ioc (2*δ) 1)] (fun H : ℝ => H ^ (ε-1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with H hH
      exact Real.rpow_nonneg (by linarith [hH.1]) _
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hi hn0, ← intervalIntegral.integral_of_le hsmall.le,
      integral_rpow (Or.inl (by linarith : -1 < ε-1)), sub_add_cancel, Real.one_rpow]
  rw [he, ← ENNReal.ofReal_mul (by positivity), ← energy_eq ε hf] at hh
  exact hh

/-- The width of one full turn. -/
def width (ε : ℝ) : ℝ := Real.exp (-1 / ε)

theorem width_power (hε : 0 < ε) : (width ε) ^ ε = (Real.exp 1)⁻¹ := by
  rw [width, ← Real.exp_mul, div_mul_cancel₀ _ hε.ne', Real.exp_neg]

theorem two_lt_exp : 2 < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)]

theorem width_small (hε : ε ∈ Ioc 0 1) : 2 * width ε < 1 := by
  have hp : 0 < width ε := Real.exp_pos _
  have hb : width ε ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (by norm_num) hε.1.le)
  have hw : width ε ≤ (Real.exp 1)⁻¹ := by
    rw [← width_power hε.1]
    simpa using Real.rpow_le_rpow_of_exponent_ge hp hb hε.2
  exact (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans_lt
    (by rw [← div_eq_mul_inv]; exact (div_lt_one (Real.exp_pos _)).mpr two_lt_exp)

/-- Integer rounding does not introduce an order-dependent constant. -/
theorem subdivision (hε : ε ∈ Ioc 0 1) :
    ∃ N : ℕ, 0 < N ∧ 2 ≤ N * width ε ∧ (N:ℝ) ^ ε ≤ 3 * Real.exp 1 := by
  let N := ⌈2 / width ε⌉₊
  have hp : 0 < width ε := Real.exp_pos _
  have hn : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  refine ⟨N, hn, (div_le_iff₀ hp).mp (Nat.le_ceil _), ?_⟩
  have hb : N * width ε ≤ 3 := by
    have h1 : (N:ℝ) < 2 / width ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 := mul_lt_mul_of_pos_right h1 hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h2
    linarith [width_small hε]
  have hq := Real.rpow_le_rpow (mul_nonneg hN.le hp.le) hb hε.1.le
  rw [Real.mul_rpow hN.le hp.le, width_power hε.1, ← div_eq_mul_inv] at hq
  apply (div_le_iff₀ (Real.exp_pos _)).mp
  have h3 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) hε.2
  exact hq.trans (by simpa using h3)

end NonLocalLib.Kernel.PhaseChain
