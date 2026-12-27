module

public import NonLocalLib.Application.E3ExcessPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Measurability of moments over variable balls
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Excess
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

variable {Φ : ℝ → ℝ}
open E3Signed

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

omit [Nontrivial E] [BorelSpace E] in
theorem variable_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : ℝ → Set E) (hS : MeasurableSet {z : ℝ × E | z.2 ∈ S z.1})
    (hs : ∀ t, MeasurableSet (S t)) (v : ℝ → E → ℝ)
    (hm : Measurable (fun z : ℝ × E => v z.1 z.2)) :
    Measurable (fun t => ∫ y in S t, v t y ∂μ) := by
  let J := {z : ℝ × E | z.2 ∈ S z.1}
  let w := fun z : ℝ × E => v z.1 z.2
  have h₀ := ((hm.indicator hS).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have he : (fun t => ∫ y, J.indicator w (t,y) ∂μ) = fun t => ∫ y in S t, v t y ∂μ := by
    funext t
    rw [← integral_indicator (hs t)]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ S t
    · rw [indicator_of_mem hy,indicator_of_mem (show (t,y) ∈ J from hy)]
    rw [indicator_of_notMem hy,indicator_of_notMem (show (t,y) ∉ J from hy)]
  rw [← he]
  exact h₀

omit [Nontrivial E] in
theorem variable_ball (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) (v : ℝ → E → ℝ)
    (hm : Measurable (fun z : ℝ × E => v z.1 z.2)) :
    Measurable (fun t => ∫ y in ball o t, v t y ∂μ) :=
  variable_integral μ (ball o) (measurableSet_lt (measurable_snd.dist measurable_const)
    measurable_fst) (fun _ => measurableSet_ball) v hm

omit [Nontrivial E] in
theorem variable_volume (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) :
    Measurable (fun t => μ.real (ball o t)) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    variable_ball μ o (fun _ _ => (1:ℝ)) measurable_const

omit [Nontrivial E] in
theorem variable_mean (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) (hu : Measurable u) :
    Measurable (ballMean μ u o) :=
  (variable_ball μ o (fun _ => u) (hu.comp measurable_snd)).div (variable_volume μ o)

end NonLocalLib.Application.E3.Excess
