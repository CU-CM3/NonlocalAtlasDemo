module

public import NonLocalLib.Kernel.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sine symbols for odd periodic differences

These estimates separate the fixed-mode limit for a shrinking horizon from
high-frequency behavior at a fixed horizon. The first only needs integrable
profiles with half mass. The latter assumes integrability after division
by the increment.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Real
open Complex (I)

noncomputable section

namespace NonLocalLib.Kernel.Periodic

/-- The scalar amplitude of the odd multiplier, for an arbitrary angular
frequency a. The ratio q often equals the radial profile divided by z. -/
def sineMoment (δ : ℝ) (q : ℝ → ℝ) (a : ℝ) : ℝ :=
  2 * ∫ z in Ioc (0 : ℝ) δ, q z * sin (a * z)

/-- A nonnegative weight with half the total mass on the positive side. -/
structure HalfMass (δ : ℝ) (ρ : ℝ → ℝ) : Prop where
  nonneg : ∀ z ∈ Ioc (0 : ℝ) δ, 0 ≤ ρ z
  finite : IntegrableOn ρ (Ioc (0 : ℝ) δ)
  mass : 2 * (∫ z in Ioc (0 : ℝ) δ, ρ z) = 1

theorem sine_ratio (ρ : ℝ → ℝ) (a : ℝ) {z : ℝ} (hz : 0 < z) :
    ρ z / z * sin (a * z) = ρ z * (a * sinc (a * z)) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [sinc_of_ne_zero (mul_ne_zero ha hz.ne')]
  field_simp

theorem HalfMass.integrable {δ : ℝ} {ρ : ℝ → ℝ} (H : HalfMass δ ρ) (a : ℝ) :
    IntegrableOn (fun z => ρ z * (a * sinc (a * z))) (Ioc (0 : ℝ) δ) := by
  have hg : Continuous (fun z : ℝ => a * sinc (a * z)) :=
    continuous_const.mul (continuous_sinc.comp (continuous_const.mul continuous_id))
  apply H.finite.mul_bdd (c := |a|) hg.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_le_one _)

theorem HalfMass.integrable_ratio {δ : ℝ} {ρ : ℝ → ℝ} (H : HalfMass δ ρ) (a : ℝ) :
    IntegrableOn (fun z => ρ z / z * sin (a * z)) (Ioc (0 : ℝ) δ) := by
  apply (H.integrable a).congr_fun _ measurableSet_Ioc
  exact fun _ hz => (sine_ratio ρ a hz.1).symm

/-- For each fixed real frequency no regularity of the family in δ is
required. The positive support shrinks to zero and has total mass 1/2. -/
theorem sine_limit {ρ : ℝ → ℝ → ℝ} (H : ∀ δ > 0, HalfMass δ (ρ δ)) (a : ℝ) :
    Tendsto (fun δ => sineMoment δ (fun z => ρ δ z / z) a) (𝓝[>] 0) (𝓝 a) := by
  let g := fun z => a * sinc (a * z)
  have hg : Continuous g := continuous_const.mul (continuous_sinc.comp
    (continuous_const.mul continuous_id))
  have hg0 : g 0 = a := by simp [g]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η, hη, hnear⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0))
    (ε / 2) (half_pos hε)
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < η := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)
  filter_upwards [self_mem_nhdsWithin, he] with δ hδ hδη
  have hw := H δ hδ
  have bound : ∀ z ∈ Ioc (0 : ℝ) δ, a - ε / 2 ≤ g z ∧ g z ≤ a + ε / 2 := by
    intro z hz
    have hd := hnear (show dist z 0 < η by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hz.1]
      exact hz.2.trans_lt hδη)
    rw [hg0, Real.dist_eq, abs_lt] at hd
    constructor <;> linarith
  have hlow : (∫ z in Ioc (0 : ℝ) δ, ρ δ z * (a - ε / 2)) ≤
      ∫ z in Ioc (0 : ℝ) δ, ρ δ z / z * sin (a * z) := by
    apply integral_mono_ae (hw.finite.mul_const _) (hw.integrable_ratio a)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [sine_ratio _ _ hz.1]
    exact mul_le_mul_of_nonneg_left (bound z hz).1 (hw.nonneg z hz)
  have hupp : (∫ z in Ioc (0 : ℝ) δ, ρ δ z / z * sin (a * z)) ≤
      ∫ z in Ioc (0 : ℝ) δ, ρ δ z * (a + ε / 2) := by
    apply integral_mono_ae (hw.integrable_ratio a) (hw.finite.mul_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [sine_ratio _ _ hz.1]
    exact mul_le_mul_of_nonneg_left (bound z hz).2 (hw.nonneg z hz)
  rw [integral_mul_const] at hlow hupp
  have hl := mul_le_mul_of_nonneg_left hlow (zero_le_two : (0 : ℝ) ≤ 2)
  have hu := mul_le_mul_of_nonneg_left hupp (zero_le_two : (0 : ℝ) ≤ 2)
  rw [← mul_assoc, hw.mass, one_mul] at hl hu
  rw [Real.dist_eq, sineMoment, abs_lt]
  constructor <;> linarith

/-- Constant ratio and a whole number of oscillations give an exact zero. -/
theorem sine_zero {δ a c : ℝ} {q : ℝ → ℝ} (hδ : 0 < δ)
    (hq : q =ᵐ[volume.restrict (Ioc (0 : ℝ) δ)] fun _ => c)
    (hperiod : ∃ m : ℤ, a * δ = m * (2 * π)) : sineMoment δ q a = 0 := by
  by_cases ha : a = 0
  · simp [ha, sineMoment]
  obtain ⟨m, hm⟩ := hperiod
  have h : (∫ z in Ioc (0 : ℝ) δ, q z * sin (a * z)) =
      ∫ z in Ioc (0 : ℝ) δ, c * sin (a * z) := by
    apply integral_congr_ae
    filter_upwards [hq] with z hz
    rw [hz]
  rw [sineMoment, h, integral_const_mul, ← intervalIntegral.integral_of_le hδ.le,
    intervalIntegral.integral_comp_mul_left Real.sin ha, integral_sin, mul_zero, hm,
    cos_zero, cos_int_mul_two_pi, sub_self, smul_zero, mul_zero, mul_zero]

/-- The Riemann–Lebesgue lemma on the zero extension, specialized to the
imaginary part of the Fourier transform at positive integer frequencies. -/
theorem sine_vanishes {δ : ℝ} {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioc (0 : ℝ) δ)) :
    Tendsto (fun n : ℕ => sineMoment δ q (2 * π * n)) atTop (𝓝 0) := by
  let p := (Ioc (0 : ℝ) δ).indicator q
  have hi : Integrable (fun z => (p z : ℂ)) :=
    (hq.integrable_indicator measurableSet_Ioc).ofReal
  let g := fun n : ℕ => fun z : ℝ => fourierChar (-(z * n)) • (p z : ℂ)
  have hlim : Tendsto (fun n => ∫ z, g n z) atTop (𝓝 0) :=
    (Real.tendsto_integral_exp_smul_cocompact (fun z => (p z : ℂ))).comp
      (tendsto_natCast_atTop_atTop.mono_right atTop_le_cocompact)
  have hform (n : ℕ) : sineMoment δ q (2 * π * n) = -2 * (∫ z, g n z).im := by
    have hg : Integrable (g n) := by
      change Integrable (fun z : ℝ => (fourierChar (-(z * n)) : ℂ) * (p z : ℂ))
      apply hi.bdd_mul (c := 1)
      · simp only [Real.fourierChar_apply]
        exact (by fun_prop : Continuous _).aestronglyMeasurable
      · exact ae_of_all _ fun _ => (Circle.norm_coe _).le
    have him : (∫ z, g n z).im = -(∫ z in Ioc (0 : ℝ) δ, q z * sin (2 * π * n * z)) := by
      change Complex.imCLM (∫ z, g n z) = _
      rw [← Complex.imCLM.integral_comp_comm hg, ← integral_indicator measurableSet_Ioc,
        ← integral_neg]
      apply integral_congr_ae
      filter_upwards with z
      change (g n z).im = _
      simp only [g, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_im, Complex.add_im,
        Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
      rw [show 2 * π * -(z * n) = -(2 * π * n * z) by ring, Real.sin_neg]
      by_cases hz : z ∈ Ioc (0 : ℝ) δ
      · simp only [p, indicator_of_mem hz]
        ring
      · simp [p, hz]
    rw [sineMoment, him]
    ring
  simp_rw [hform]
  simpa using (hlim.im.const_mul (-2 : ℝ))

end NonLocalLib.Kernel.Periodic
