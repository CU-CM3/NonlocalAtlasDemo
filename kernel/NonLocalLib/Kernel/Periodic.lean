module

public import NonLocalLib.Kernel.Profile
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Periodic integral operators and their Fourier multipliers

A three-point stencil is evaluated **before** multiplication by a possibly
singular kernel. Spatial translation is on a circle of arbitrary period.
The increment measure can be continuous or atomic.
-/

@[expose] public section

open MeasureTheory Function Set Real
open AddCircle (toCircle_add haarAddCircle)
open Complex (I)

noncomputable section

namespace NonLocalLib.Kernel.Periodic

variable {T : ℝ} {Z : Type*} [MeasurableSpace Z]

/-- Angular frequency on a circle of length T. -/
def frequency (T : ℝ) (n : ℤ) : ℝ := 2 * π * n / T

theorem wave_add (n : ℤ) (x y : AddCircle T) :
    AddCircle.fourier n (x + y) = AddCircle.fourier n x * AddCircle.fourier n y := by
  simp only [AddCircle.fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]

theorem wave_phase (n : ℤ) (r : ℝ) :
    AddCircle.fourier n (r : AddCircle T) = (Real.cos (frequency T n * r) : ℂ) +
      (Real.sin (frequency T n * r) : ℂ) * I := by
  rw [AddCircle.fourier_coe_apply, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
  congr 1
  unfold frequency
  push_cast
  ring

theorem wave_phase_neg (n : ℤ) (r : ℝ) :
    AddCircle.fourier n (-(r : AddCircle T)) = (Real.cos (frequency T n * r) : ℂ) -
      (Real.sin (frequency T n * r) : ℂ) * I := by
  rw [← QuotientAddGroup.mk_neg, wave_phase, mul_neg, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, neg_mul, sub_eq_add_neg]

/-- A linear combination of the forward, backward and unshifted sample
with arbitrary complex coefficients. -/
structure Stencil where
  forward : ℂ
  backward : ℂ
  center : ℂ

/-- Odd difference u(x+h) − u(x−h). -/
def odd : Stencil := ⟨1, -1, 0⟩

/-- Positive centered difference 2u(x) − u(x+h) − u(x−h). -/
def even : Stencil := ⟨-1, -1, 2⟩

namespace Stencil

variable (S : Stencil)

def sample (r : ℝ) (u : AddCircle T → ℂ) (x : AddCircle T) : ℂ :=
  S.forward * u (x + (r : AddCircle T)) + S.backward * u (x + -(r : AddCircle T)) +
    S.center * u x

def factor (T : ℝ) (n : ℤ) (r : ℝ) : ℂ :=
  S.forward * AddCircle.fourier n (r : AddCircle T) + S.backward * AddCircle.fourier n (-(r : AddCircle T)) +
    S.center

def action (ν : Measure Z) (q r : Z → ℝ) (u : AddCircle T → ℂ) (x : AddCircle T) : ℂ :=
  ∫ z, (q z : ℂ) * S.sample (r z) u x ∂ν

def symbol (T : ℝ) (ν : Measure Z) (q r : Z → ℝ) (n : ℤ) : ℂ :=
  ∫ z, (q z : ℂ) * S.factor T n (r z) ∂ν

theorem sample_wave (n : ℤ) (r : ℝ) (x : AddCircle T) :
    S.sample r (AddCircle.fourier n) x = S.factor T n r * AddCircle.fourier n x := by
  rw [sample, factor, wave_add, wave_add]
  ring

/-- The pointwise mode identity is algebraic. To use it as a spatial
integral formula one must also check integrability of the weighted factor. -/
theorem action_wave (ν : Measure Z) (q r : Z → ℝ) (n : ℤ) (x : AddCircle T) :
    S.action ν q r (AddCircle.fourier n) x = S.symbol T ν q r n * AddCircle.fourier n x := by
  simp only [action, sample_wave, symbol, ← mul_assoc, integral_mul_const]

/-- An actual finite Fourier synthesis under the integral. Only the products
after cancellation are assumed integrable. -/
theorem action_sum (ν : Measure Z) (q r : Z → ℝ) (s : Finset ℤ) (a : ℤ → ℂ)
    (h : ∀ n ∈ s, Integrable (fun z => (q z : ℂ) * S.factor T n (r z)) ν)
    (x : AddCircle T) :
    S.action ν q r (fun y => ∑ n ∈ s, a n * AddCircle.fourier n y) x =
      ∑ n ∈ s, S.symbol T ν q r n * a n * AddCircle.fourier n x := by
  let g := fun n z => (q z : ℂ) * S.factor T n (r z) * a n * AddCircle.fourier n x
  have hg : ∀ n ∈ s, Integrable (g n) ν := fun n hn => ((h n hn).mul_const _).mul_const _
  calc
    _ = ∫ z, ∑ n ∈ s, g n z ∂ν := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [sample, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      unfold g factor
      rw [wave_add, wave_add]
      ring
    _ = _ := by
      rw [integral_finsetSum s hg]
      simp only [g, symbol, integral_mul_const]

end Stencil

theorem odd_sample (h : ℝ) (u : AddCircle T → ℂ) (x : AddCircle T) :
    odd.sample h u x = u (x + (h : AddCircle T)) - u (x - (h : AddCircle T)) := by
  simp [odd, Stencil.sample, sub_eq_add_neg]

theorem even_sample (h : ℝ) (u : AddCircle T → ℂ) (x : AddCircle T) :
    even.sample h u x = 2 * u x - u (x + (h : AddCircle T)) - u (x - (h : AddCircle T)) := by
  simp only [even, Stencil.sample, sub_eq_add_neg]
  ring

theorem odd_factor (T : ℝ) (n : ℤ) (h : ℝ) :
    odd.factor T n h = I * 2 * Real.sin (frequency T n * h) := by
  rw [Stencil.factor, wave_phase, wave_phase_neg]
  unfold odd
  dsimp
  ring

theorem even_factor (T : ℝ) (n : ℤ) (h : ℝ) :
    even.factor T n h = 2 * (Symbol.gap (frequency T n * h) : ℂ) := by
  rw [Stencil.factor, wave_phase, wave_phase_neg, Symbol.gap]
  unfold even
  dsimp
  push_cast
  ring

theorem odd_symbol (T : ℝ) (ν : Measure Z) (q r : Z → ℝ) (n : ℤ) :
    odd.symbol T ν q r n =
      I * ((2 * ∫ z, q z * Real.sin (frequency T n * r z) ∂ν : ℝ) : ℂ) := by
  rw [Stencil.symbol, Complex.ofReal_mul, ← integral_complex_ofReal,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [odd_factor]
  push_cast
  ring

theorem even_symbol (T : ℝ) (ν : Measure Z) (q r : Z → ℝ) (n : ℤ) :
    even.symbol T ν q r n =
      ((2 * ∫ z, q z * Symbol.gap (frequency T n * r z) ∂ν : ℝ) : ℂ) := by
  rw [Stencil.symbol, Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [even_factor]
  push_cast
  ring

section Analysis

variable [Fact (0 < T)] {u : AddCircle T → ℂ} {ν : Measure Z}

/-- Translating the input multiplies the Fourier coefficient by a phase. -/
theorem coefficient_shift (u : AddCircle T → ℂ) (n : ℤ) (y : AddCircle T) :
    AddCircle.fourierCoeff (fun x => u (x + y)) n = AddCircle.fourier n y * AddCircle.fourierCoeff u n := by
  have hneg : AddCircle.fourier (-n) (-y) = AddCircle.fourier n y := by
    simp only [AddCircle.fourier_apply, neg_smul, smul_neg, neg_neg]
  unfold AddCircle.fourierCoeff
  simp only [smul_eq_mul]
  rw [← integral_sub_right_eq_self (fun x => AddCircle.fourier (-n) x * u (x + y)) y,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [sub_add_cancel, sub_eq_add_neg, wave_add, hneg]
  ring

theorem Stencil.coefficient_sample (S : Stencil) (hu : Integrable u haarAddCircle)
    (n : ℤ) (r : ℝ) :
    AddCircle.fourierCoeff (S.sample r u) n = S.factor T n r * AddCircle.fourierCoeff u n := by
  let y : AddCircle T := r
  let a := fun x => S.forward * u (x + y)
  let b := fun x => S.backward * u (x + -y)
  let c := fun x => S.center * u x
  have ha : Integrable a haarAddCircle := (hu.comp_add_right y).const_mul _
  have hb : Integrable b haarAddCircle := (hu.comp_add_right (-y)).const_mul _
  have hc : Integrable c haarAddCircle := hu.const_mul _
  change AddCircle.fourierCoeff (a + b + c) n = _
  rw [AddCircle.fourierCoeff_add (ha.add hb) hc, AddCircle.fourierCoeff_add ha hb, Pi.add_apply, Pi.add_apply]
  unfold a b c y
  rw [AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_const_mul,
    coefficient_shift, coefficient_shift, Stencil.factor]
  ring

variable [SFinite ν]

/-- Fourier extraction commutes with integration under a true product L¹ bound. -/
theorem coefficient_integral {F : AddCircle T → Z → ℂ}
    (hF : Integrable (uncurry F) (haarAddCircle.prod ν)) (n : ℤ) :
    AddCircle.fourierCoeff (fun x => ∫ z, F x z ∂ν) n = ∫ z, AddCircle.fourierCoeff (fun x => F x z) n ∂ν := by
  have hi : Integrable (fun p : AddCircle T × Z => AddCircle.fourier (-n) p.1 * F p.1 p.2)
      (haarAddCircle.prod ν) := by
    apply hF.bdd_mul (c := 1) (AddCircle.fourier (-n)).continuous.aestronglyMeasurable.comp_fst
    filter_upwards with p
    exact (Circle.norm_coe _).le
  unfold AddCircle.fourierCoeff
  simp only [smul_eq_mul, ← integral_const_mul]
  exact integral_integral_swap hi

/-- Fourier multiplier identity for general integrable periodic data.
The product hypothesis concerns the already combined stencil. -/
theorem Stencil.coefficient_action (S : Stencil) (q r : Z → ℝ)
    (hu : Integrable u haarAddCircle)
    (h : Integrable (fun p : AddCircle T × Z => (q p.2 : ℂ) * S.sample (r p.2) u p.1)
      (haarAddCircle.prod ν)) (n : ℤ) :
    AddCircle.fourierCoeff (S.action ν q r u) n = S.symbol T ν q r n * AddCircle.fourierCoeff u n := by
  unfold Stencil.action Stencil.symbol
  rw [coefficient_integral (F := fun x z => (q z : ℂ) * S.sample (r z) u x) h,
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  rw [AddCircle.fourierCoeff_const_mul, S.coefficient_sample hu, mul_assoc]

end Analysis

section Diffusion

open Symbol

local instance period_pos : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- Positive second difference on the 2π-circle with a rescaled horizon.
The physical regime is δ > 0. The profile can be singular at the origin. -/
def diffusion (ρ : ℝ → ℝ) (δ : ℝ) (u : AddCircle (2 * π) → ℂ)
    (x : AddCircle (2 * π)) : ℂ :=
  (((δ ^ 2)⁻¹ : ℝ) : ℂ) *
    even.action (volume.restrict (Ioc (0 : ℝ) 1)) ρ (fun z => δ * z) u x

theorem frequency_two_pi (n : ℤ) : frequency (2 * π) n = n := by
  rw [frequency, mul_comm (2 * π), mul_div_cancel_right₀ _ (by positivity)]

theorem factor_profile (ρ : ℝ → ℝ) (δ : ℝ) (n : ℤ) (z : ℝ) :
    (ρ z : ℂ) * even.factor (2 * π) n (δ * z) =
      2 * (mode ρ (δ * |(n : ℝ)|) z : ℂ) := by
  have hgap : gap ((n : ℝ) * (δ * z)) = gap (δ * |(n : ℝ)| * z) := by
    rcases abs_choice (n : ℝ) with h | h
    · rw [h]
      congr 1
      ring
    · rw [h, show δ * -(n : ℝ) * z = -((n : ℝ) * (δ * z)) by ring]
      simp only [gap, Real.cos_neg]
  rw [even_factor, frequency_two_pi, hgap, mode, Complex.ofReal_mul]
  ring

theorem integrable_factor_profile {ρ : ℝ → ℝ} (H : Normalized ρ) (δ : ℝ) (n : ℤ) :
    IntegrableOn (fun z => (ρ z : ℂ) * even.factor (2 * π) n (δ * z)) (Ioc (0 : ℝ) 1) := by
  simp only [factor_profile]
  exact ((H.integrable _).ofReal (𝕜 := ℂ)).const_mul 2

/-- Absolute integrability of the spatial second difference for a single
mode, proved from the profile's second moment. -/
theorem integrable_diffusion_wave {ρ : ℝ → ℝ} (H : Normalized ρ) (δ : ℝ) (n : ℤ)
    (x : AddCircle (2 * π)) :
    IntegrableOn (fun z => (ρ z : ℂ) *
      (2 * AddCircle.fourier n x - AddCircle.fourier n (x + (↑(δ * z) : AddCircle (2 * π))) -
        AddCircle.fourier n (x - (↑(δ * z) : AddCircle (2 * π))))) (Ioc (0 : ℝ) 1) := by
  have hi := integrable_factor_profile H δ n
  apply (hi.mul_const (AddCircle.fourier n x)).congr
  filter_upwards with z
  rw [mul_assoc, ← Stencil.sample_wave, even_sample]

theorem diffusion_symbol (ρ : ℝ → ℝ) (δ : ℝ) (n : ℤ) :
    (((δ ^ 2)⁻¹ : ℝ) : ℂ) *
      even.symbol (2 * π) (volume.restrict (Ioc (0 : ℝ) 1)) ρ (fun z => δ * z) n =
        (eigen ρ δ n : ℂ) := by
  simp only [Stencil.symbol, factor_profile, integral_const_mul, integral_complex_ofReal,
    eigen, half, div_eq_mul_inv]
  push_cast
  ring

theorem diffusion_wave (ρ : ℝ → ℝ) (δ : ℝ) (n : ℤ) (x : AddCircle (2 * π)) :
    diffusion ρ δ (AddCircle.fourier n) x = (eigen ρ δ n : ℂ) * AddCircle.fourier n x := by
  rw [diffusion, Stencil.action_wave, ← mul_assoc, diffusion_symbol]

/-- Exact action of the spatial operator on a trigonometric polynomial.
Neither the profile nor the separated translates need be integrable. -/
theorem diffusion_sum {ρ : ℝ → ℝ} (H : Normalized ρ)
    (δ : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (x : AddCircle (2 * π)) :
    diffusion ρ δ (fun y => ∑ n ∈ s, a n * AddCircle.fourier n y) x =
      ∑ n ∈ s, (eigen ρ δ n : ℂ) * a n * AddCircle.fourier n x := by
  rw [diffusion, even.action_sum _ _ _ s a (fun n _ => integrable_factor_profile H δ n),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [← mul_assoc, ← mul_assoc, diffusion_symbol]

/-- The same identification for all Fourier coefficients under product
integrability of the combined difference on circle × positive increments. -/
theorem diffusion_coefficient {ρ : ℝ → ℝ} {δ : ℝ} {u : AddCircle (2 * π) → ℂ}
    (hu : Integrable u haarAddCircle)
    (h : Integrable (fun p : AddCircle (2 * π) × ℝ =>
      (ρ p.2 : ℂ) * even.sample (δ * p.2) u p.1)
      (haarAddCircle.prod (volume.restrict (Ioc (0 : ℝ) 1)))) (n : ℤ) :
    AddCircle.fourierCoeff (diffusion ρ δ u) n =
      (eigen ρ δ n : ℂ) * AddCircle.fourierCoeff u n := by
  unfold diffusion
  rw [AddCircle.fourierCoeff_const_mul, even.coefficient_action ρ (fun z => δ * z) hu h,
    ← mul_assoc, diffusion_symbol]

end Diffusion

end NonLocalLib.Kernel.Periodic
