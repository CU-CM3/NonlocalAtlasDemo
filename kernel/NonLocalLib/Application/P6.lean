module

public import NonLocalLib.Kernel.OddProfile
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# P6 · Fourier factors for the first-order nonlocal gradient

Du and Tian, arXiv:1710.05119v1, Section 5. The period is one. The
positive half of the horizon carries the ratio ρδ(z) / z. Real cosines
supply mean-zero counterexamples without a complexification assumption
on the underlying displacement.
-/

@[expose] public section

open MeasureTheory Filter Topology Real Set
open AddCircle (haarAddCircle)
open Complex (I)
open NonLocalLib.Kernel.Periodic

noncomputable section

namespace NonLocalLib.Application.P6

local instance period_pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Torus := AddCircle (1 : ℝ)

def factor (δ : ℝ) (ρ : ℝ → ℝ) (n : ℤ) : ℝ :=
  sineMoment δ (fun z => ρ z / z) (2 * π * n)

def gradient (δ : ℝ) (ρ : ℝ → ℝ) (u : Torus → ℂ) : Torus → ℂ :=
  odd.action (volume.restrict (Ioc (0 : ℝ) δ)) (fun z => ρ z / z) id u

def realGradient (δ : ℝ) (ρ : ℝ → ℝ) (u : Torus → ℝ) (x : Torus) : ℝ :=
  ∫ z in Ioc (0 : ℝ) δ, ρ z / z * (u (x + (z : Torus)) - u (x - (z : Torus)))

/-- Absolute convergence of the combined difference at x. -/
def ValidAt (δ : ℝ) (ρ : ℝ → ℝ) (u : Torus → ℝ) (x : Torus) : Prop :=
  IntegrableOn (fun z => ρ z / z * (u (x + (z : Torus)) - u (x - (z : Torus))))
    (Ioc (0 : ℝ) δ)

-- claim: P6-result-2@1
/-- Lemma 1, (5.2)–(5.3), pp. 8–10. The Fourier multiplier is obtained
from the spatial odd difference for integrable periodic fields with an
integrable combined difference on circle × increments. The limit at every
fixed mode needs only nonnegative profiles of positive-side mass 1/2.
This is not a lower bound uniform in the frequency. -/
theorem symbolAndLimit {ρ : ℝ → ℝ → ℝ} (H : ∀ δ > 0, HalfMass δ (ρ δ)) (n : ℤ) :
    (∀ δ > 0, ∀ u : Torus → ℂ, Integrable u haarAddCircle →
      Integrable (fun p : Torus × ℝ => ((ρ δ p.2 / p.2 : ℝ) : ℂ) *
        (u (p.1 + (p.2 : Torus)) - u (p.1 - (p.2 : Torus))))
        (haarAddCircle.prod (volume.restrict (Ioc (0 : ℝ) δ))) →
      AddCircle.fourierCoeff (gradient δ (ρ δ) u) n =
        I * factor δ (ρ δ) n * AddCircle.fourierCoeff u n) ∧
    Tendsto (fun δ => factor δ (ρ δ) n) (𝓝[>] 0) (𝓝 (2 * π * n)) := by
  refine ⟨?_, sine_limit H _⟩
  intro δ _ u hu h
  unfold gradient
  simp_rw [← odd_sample] at h
  rw [odd.coefficient_action _ _ hu h, odd_symbol]
  simp only [id, frequency, div_one, factor, sineMoment]

#print axioms symbolAndLimit

def cosine (n : ℤ) (x : Torus) : ℝ := (AddCircle.fourier n x).re
def sine (n : ℤ) (x : Torus) : ℝ := (AddCircle.fourier n x).im

theorem cosine_continuous (n : ℤ) : Continuous (cosine n) :=
  Complex.continuous_re.comp (AddCircle.fourier n).continuous

theorem cosine_mean {n : ℤ} (hn : n ≠ 0) : (∫ x, cosine n x ∂haarAddCircle) = 0 := by
  have hi : Integrable (AddCircle.fourier n) (haarAddCircle (T := 1)) :=
    (AddCircle.fourier n).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h : (∫ x : Torus, AddCircle.fourier n x ∂haarAddCircle) = 0 := by
    have heq := congrFun (AddCircle.fourierCoeff_fourier (T := 1) n) 0
    simpa only [AddCircle.fourierCoeff, neg_zero, AddCircle.fourier_zero, one_smul,
      Pi.single_eq_of_ne hn.symm] using heq
  change (∫ x : Torus, Complex.reCLM (AddCircle.fourier n x) ∂haarAddCircle) = 0
  rw [Complex.reCLM.integral_comp_comm hi, h, map_zero]

theorem trig_mass {n : ℤ} (hn : n ≠ 0) :
    (∫ x, cosine n x ^ 2 ∂haarAddCircle) = 1 / 2 ∧
      (∫ x, sine n x ^ 2 ∂haarAddCircle) = 1 / 2 := by
  have h₂ : n + n ≠ 0 := by omega
  have hi : Integrable (cosine (n + n)) haarAddCircle :=
    (cosine_continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have point (x : Torus) :
      cosine n x ^ 2 = (1 / 2) * (1 + cosine (n + n) x) ∧
      sine n x ^ 2 = (1 / 2) * (1 - cosine (n + n) x) := by
    let w := AddCircle.fourier n x
    have hw : w.re * w.re + w.im * w.im = 1 := by
      have hnorm : ‖w‖ = 1 := Circle.norm_coe _
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
    have heq : cosine (n + n) x = w.re * w.re - w.im * w.im := by
      rw [cosine, AddCircle.fourier_add, Complex.mul_re]
    rw [heq]
    change w.re ^ 2 = _ ∧ w.im ^ 2 = _
    constructor <;> linarith
  constructor
  · simp_rw [fun x => (point x).1]
    rw [integral_const_mul, integral_add (integrable_const _) hi, cosine_mean h₂]
    simp
  · simp_rw [fun x => (point x).2]
    rw [integral_const_mul, integral_sub (integrable_const _) hi, cosine_mean h₂]
    simp

theorem cosine_difference (n : ℤ) (x : Torus) (z : ℝ) :
    cosine n (x + (z : Torus)) - cosine n (x - (z : Torus)) =
      (-2 * sine n x) * sin (2 * π * n * z) := by
  unfold cosine sine
  rw [sub_eq_add_neg x, wave_add, wave_add, wave_phase, wave_phase_neg]
  simp only [frequency, div_one, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_im, Complex.I_re]
  ring

variable {δ : ℝ} {ρ : ℝ → ℝ} {n : ℤ}

theorem cosine_valid (hq : IntegrableOn (fun z => ρ z / z) (Ioc (0 : ℝ) δ))
    (n : ℤ) (x : Torus) : ValidAt δ ρ (cosine n) x := by
  have h : IntegrableOn (fun z => ρ z / z * sin (2 * π * n * z)) (Ioc (0 : ℝ) δ) := by
    have hc : Continuous (fun z : ℝ => sin (2 * π * n * z)) := by fun_prop
    apply hq.mul_bdd (c := 1) hc.aestronglyMeasurable
    exact ae_of_all _ fun _ => abs_sin_le_one _
  apply (h.const_mul (-2 * sine n x)).congr
  filter_upwards with z
  rw [cosine_difference]
  ring

theorem cosine_gradient (δ : ℝ) (ρ : ℝ → ℝ) (n : ℤ) (x : Torus) :
    realGradient δ ρ (cosine n) x = -factor δ ρ n * sine n x := by
  unfold realGradient factor sineMoment
  calc
    _ = ∫ z in Ioc (0 : ℝ) δ, (-2 * sine n x) * (ρ z / z * sin (2 * π * n * z)) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [cosine_difference]
      ring
    _ = _ := by rw [integral_const_mul]; ring

theorem cosine_energy (hn : n ≠ 0) (δ : ℝ) (ρ : ℝ → ℝ) :
    (∫ x, realGradient δ ρ (cosine n) x ^ 2 ∂haarAddCircle) = factor δ ρ n ^ 2 / 2 := by
  simp_rw [cosine_gradient, mul_pow, neg_sq]
  rw [integral_const_mul, (trig_mass hn).2]
  ring

-- claim: P6-result-3@1
/-- Section 5, p. 10. A constant ratio and integer kδ yield a real
mean-zero cosine of squared norm 1/2. Its spatial gradient is absolutely
convergent and identically zero. The resonance hypothesis is required for
this construction. It does not characterize all zero-energy modes. -/
theorem zeroMode {c : ℝ} (hδ : 0 < δ) (hn : n ≠ 0)
    (hr : (fun z => ρ z / z) =ᵐ[volume.restrict (Ioc (0 : ℝ) δ)] fun _ => c)
    (hm : ∃ m : ℤ, (n : ℝ) * δ = m) :
    factor δ ρ n = 0 ∧ (∫ x, cosine n x ∂haarAddCircle) = 0 ∧
    (∫ x, cosine n x ^ 2 ∂haarAddCircle) = 1 / 2 ∧
    ∀ x, ValidAt δ ρ (cosine n) x ∧ realGradient δ ρ (cosine n) x = 0 := by
  obtain ⟨m, hm⟩ := hm
  have hzero : factor δ ρ n = 0 := by
    apply sine_zero hδ hr
    exact ⟨m, by rw [← hm]; ring⟩
  have hq : IntegrableOn (fun z => ρ z / z) (Ioc (0 : ℝ) δ) :=
    (integrableOn_const (by simp)).congr_fun_ae hr.symm
  refine ⟨hzero, cosine_mean hn, (trig_mass hn).1, fun x => ⟨cosine_valid hq n x, ?_⟩⟩
  rw [cosine_gradient, hzero, neg_zero, zero_mul]

#print axioms zeroMode

-- claim: P6-result-4@1
/-- Section 5, p. 10. At a fixed horizon an integrable ratio forces
high-frequency decay by Riemann–Lebesgue. For every proposed positive
constant, a continuous real mean-zero field with an absolutely convergent
spatial gradient violates the proposed energy bound. No single exact zero
at a finite frequency is assumed. -/
theorem highFrequencyLoss (hq : IntegrableOn (fun z => ρ z / z) (Ioc (0 : ℝ) δ)) :
    Tendsto (fun n : ℕ => factor δ ρ n) atTop (𝓝 0) ∧
    ∀ C : ℝ, 0 < C → ∃ u : Torus → ℝ, Continuous u ∧ (∀ x, ValidAt δ ρ u x) ∧
      (∫ x, u x ∂haarAddCircle) = 0 ∧
      C * (∫ x, realGradient δ ρ u x ^ 2 ∂haarAddCircle) < ∫ x, u x ^ 2 ∂haarAddCircle := by
  have ht : Tendsto (fun n : ℕ => factor δ ρ n) atTop (𝓝 0) := by
    simpa only [factor, Int.cast_natCast] using sine_vanishes hq
  refine ⟨ht, fun C _ => ?_⟩
  have he : Tendsto (fun n : ℕ => C * (factor δ ρ n ^ 2 / 2)) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero] using
      ((ht.pow 2).div_const 2).const_mul C
  obtain ⟨m, hm, hsmall⟩ :=
    ((eventually_gt_atTop 0).and (he.eventually (gt_mem_nhds (half_pos zero_lt_one)))).exists
  have hn : (m : ℤ) ≠ 0 := by omega
  refine ⟨cosine m, cosine_continuous _, cosine_valid hq _, cosine_mean hn, ?_⟩
  rw [cosine_energy hn, (trig_mass hn).1]
  exact hsmall

#print axioms highFrequencyLoss

end NonLocalLib.Application.P6
