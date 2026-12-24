module

public import NonLocalLib.Application.P3
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P3 · Continuity of the homogeneous Fourier propagator

Du and Zhou (2011), p. 231. A uniform energy bound alone does
not prove time continuity. Use the bound as a majorant on each
spectral component and then apply dominated convergence.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P3Homogeneous

open Real MeasureTheory Filter Topology

def sine (a t : ℝ) := t * sinc (a*t)

theorem sineEnergy {T t : ℝ} (ht : |t| ≤ T) (a : ℝ) :
    (1+a^2) * sine a t ^ 2 ≤ 1 + T^2 := by
  have h₁ : |sine a t| ≤ T := by
    rw [sine, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_le_one _)).trans ht
  have h₂ : a * sine a t = sin (a*t) := by
    rw [sine, ← mul_assoc]
    by_cases h : a*t = 0
    · rw [h, zero_mul, sin_zero]
    rw [sinc_of_ne_zero h, mul_div_cancel₀ _ h]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one (a*t)) 2
  rw [sq_abs] at h₃
  rw [sq_abs, ← h₂, mul_pow] at h₄
  linarith only [h₃, h₄]

def mode (a g h t : ℝ) := cos (a*t)*g + sine a t*h

theorem bound {T t : ℝ} (ht : |t| ≤ T) (a g h : ℝ) :
    (1+a^2)*mode a g h t^2 ≤ 2*((1+a^2)*g^2 + (1+T^2)*h^2) := by
  have hc := pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one (a*t)) 2
  rw [sq_abs, one_pow] at hc
  have h₁ := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (1+a^2)*g^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (sineEnergy ht a) (sq_nonneg h)
  unfold mode
  linarith only [h₁, h₂, mul_nonneg (show 0 ≤ 1+a^2 by positivity)
    (sq_nonneg (cos (a*t)*g - sine a t*h))]

-- claim: P3-t2-22@1
/-- Theorem 2.22, the homogeneous part of (2.36). In a diagonal
basis with squared frequency a², prove time continuity in the energy
norm from finite-energy initial data. ξ includes the mode and the
real/imaginary part. Assumes measurability and the Fourier representation.
The forcing convolution in (2.37) and well-posedness remain separate. -/
theorem continuity {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a g h : X → ℝ) {T t : ℝ} (s : ℕ → ℝ)
    (ht : |t| ≤ T) (hs : ∀ n, |s n| ≤ T) (hl : Tendsto s atTop (𝓝 t))
    (hg : Integrable (fun ξ => (1+(a ξ)^2)*(g ξ)^2) μ)
    (hh : Integrable (fun ξ => (h ξ)^2) μ)
    (hm : ∀ n, AEStronglyMeasurable (fun ξ => (1+(a ξ)^2) *
      (mode (a ξ) (g ξ) (h ξ) (s n) - mode (a ξ) (g ξ) (h ξ) t)^2) μ) :
    Tendsto (fun n => ∫ ξ, (1+(a ξ)^2) *
      (mode (a ξ) (g ξ) (h ξ) (s n) - mode (a ξ) (g ξ) (h ξ) t)^2 ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero X ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence _ hm
    ((hg.add (hh.const_mul (1+T^2))).const_mul 8) (fun n => ?_) ?_
  · filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
    linarith only [bound (hs n) (a ξ) (g ξ) (h ξ), bound ht (a ξ) (g ξ) (h ξ),
      mul_nonneg (show 0 ≤ 1+(a ξ)^2 by positivity)
        (sq_nonneg (mode (a ξ) (g ξ) (h ξ) (s n) + mode (a ξ) (g ξ) (h ξ) t))]
  · filter_upwards with ξ
    have hc : Continuous (mode (a ξ) (g ξ) (h ξ)) :=
      ((continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const).add
        ((continuous_id.mul (continuous_sinc.comp (continuous_const.mul continuous_id))).mul
          continuous_const)
    simpa using (((hc.continuousAt.tendsto.comp hl).sub_const
      (mode (a ξ) (g ξ) (h ξ) t)).pow 2).const_mul (1+(a ξ)^2)
#print axioms continuity

end NonLocalLib.Application.P3Homogeneous
