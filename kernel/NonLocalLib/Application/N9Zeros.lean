module

public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N9 · Oscillations in a reduced radial symbol

For d = 3, β = -5/2, δ = 1, angular integration followed by integration
by parts suggests the scaled profile -t² b(t) / (4π) below, where t = 2πk.
The angular reduction is not formalized here. The Fourier convention is
exp(-2πikr), so the imaginary part has a minus sign.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped FourierTransform
namespace NonLocalLib.Application.N9Zeros

def weight : ℝ → ℂ :=
  fun r => ((Set.Ioo (0 : ℝ) 1).indicator (fun s => s ^ (-(1/2 : ℝ))) r : ℝ)

theorem weight_integrable : Integrable weight := by
  refine Integrable.ofReal (f := (Set.Ioo (0 : ℝ) 1).indicator
    (fun s => s ^ (-(1/2 : ℝ)))) ?_
  rw [integrable_indicator_iff measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  norm_num

def remainder (k : ℝ) := (3 / 2 : ℝ) * (𝓕 weight k).im

def profile (k : ℝ) := Real.sin (2 * Real.pi * k) + remainder k

lemma profile_continuous : Continuous profile := by
  have hc : Continuous (𝓕 weight) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ weight_integrable
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).add
    (continuous_const.mul (Complex.continuous_im.comp hc))

lemma small : Tendsto remainder atTop (𝓝 0) := by
  have hh : Tendsto (𝓕 weight) atTop (𝓝 0) :=
    (Real.zero_at_infty_fourier weight).mono_left atTop_le_cocompact
  unfold remainder
  simpa using ((Complex.continuous_im.tendsto 0).comp hh).const_mul (3/2 : ℝ)

-- claim: N9-result-7@1
/-- Figure 3.1, upper-right panel. In the analytically reduced model
there is a change of sign in each sufficiently late period and therefore a
zero between the two sample points. This proves no claim about integer
Fourier modes, a specific plot range or the two-dimensional example. -/
theorem crossing : ∀ᶠ n : ℕ in atTop,
    0 < profile (n + 1 / 4) ∧ profile (n + 3 / 4) < 0 ∧
    ∃ k ∈ Set.Ioo (n + 1 / 4 : ℝ) (n + 3 / 4), profile k = 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (small.eventually
    (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop m)] with n hn
  have h₁ : 0 < profile (n + 1 / 4) := by
    unfold profile
    rw [show 2 * Real.pi * (n + 1 / 4) =
      Real.pi / 2 + n * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    linarith [(hm (n + 1 / 4) (by linarith)).1]
  have h₂ : profile (n + 3 / 4) < 0 := by
    unfold profile
    rw [show 2 * Real.pi * (n + 3 / 4) =
      (Real.pi / 2 + Real.pi) + n * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    linarith [(hm (n + 3 / 4) (by linarith)).2]
  obtain ⟨k, ⟨hk, hk'⟩, h⟩ := intermediate_value_Icc' (by linarith :
    (n + 1 / 4 : ℝ) ≤ n + 3 / 4) profile_continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h₂.le, h₁.le⟩)
  refine ⟨h₁, h₂, k, ⟨hk.lt_of_ne ?_, hk'.lt_of_ne ?_⟩, h⟩
  · rintro rfl
    exact h₁.ne' h
  · rintro rfl
    exact h₂.ne h

#print axioms crossing

end NonLocalLib.Application.N9Zeros
