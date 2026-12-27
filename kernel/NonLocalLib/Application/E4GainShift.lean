module

public import NonLocalLib.Application.E4GainAdmissible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Translation of local energies and their domains
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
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

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]
def moveBy (u : E → ℝ) (ξ : E) := fun x => u (x+ξ)
def diff (u : E → ℝ) (ξ x : E) := u (x+ξ)-u x

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem move_ball (o ξ : E) (r : ℝ) : (fun x => x+ξ) ⁻¹' ball (o+ξ) r = ball o r := by
  ext x
  simp only [mem_preimage,mem_ball,dist_add_right]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem inside_move (μ : Measure E) [μ.IsAddHaarMeasure] (o ξ : E) (r : ℝ) :
    MeasurePreserving (fun x => x+ξ) (μ.restrict (ball o r)) (μ.restrict (ball (o+ξ) r)) := by
  have h := (measurePreserving_add_right μ ξ).restrict_preimage
    (show MeasurableSet (ball (o+ξ) r) from measurableSet_ball)
  rwa [move_ball] at h

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem space_move {ν ν' : Measure E} [SFinite ν] [SFinite ν']
    (h : MeasurePreserving (fun x => x+ξ) ν ν') (hu : Space ν' p a u) :
    Space ν p a (moveBy u ξ) := by
  refine ⟨hu.measurable.comp h.measurable,
    (h.integrable_comp hu.finite.aestronglyMeasurable).mpr hu.finite,?_⟩
  refine ((h.prod h).integrable_comp hu.seminorm.aestronglyMeasurable).mpr hu.seminorm |>.congr ?_
  filter_upwards with z
  rcases z with ⟨x,y⟩
  simp only [Function.comp_apply,Prod.map_apply,density,moveBy,add_sub_add_right_eq_sub]

omit [FiniteDimensional ℝ E] in
theorem moved_tail (μ : Measure E) [μ.IsAddHaarMeasure] (ξ o : E) (u : E → ℝ) (p σ r : ℝ) :
    outside μ p σ (moveBy u ξ) o r = outside μ p σ u (o+ξ) r := by
  unfold E4.Bound.outside
  rw [← integral_indicator measurableSet_ball.compl,← integral_indicator measurableSet_ball.compl,
    ← integral_add_right_eq_self ((ball (o+ξ) r)ᶜ.indicator
      (far p (dim E+σ) u (o+ξ))) ξ]
  apply integral_congr_ae
  filter_upwards with x
  have he : x+ξ ∈ (ball (o+ξ) r)ᶜ ↔ x ∈ (ball o r)ᶜ := by
    simp only [mem_compl_iff,mem_ball,dist_add_right]
  by_cases hx : x ∈ (ball o r)ᶜ
  · rw [indicator_of_mem hx,indicator_of_mem (he.mpr hx)]
    simp only [far,moveBy,add_sub_add_right_eq_sub]
  rw [indicator_of_notMem hx,indicator_of_notMem (mt he.mp hx)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem remote_move (hu : Remote μ p a u) (ξ : E) : Remote μ p a (moveBy u ξ) := by
  intro o r hr
  have h := (measurePreserving_add_right μ ξ).restrict_preimage
    (show MeasurableSet (ball (o+ξ) r)ᶜ from measurableSet_ball.compl)
  rw [preimage_compl,move_ball] at h
  have hi := hu (o+ξ) r hr
  refine ((h.integrable_comp hi.aestronglyMeasurable).mpr hi).congr ?_
  filter_upwards with x
  simp only [Function.comp_apply,far,moveBy,add_sub_add_right_eq_sub]

end NonLocalLib.Application.E4.Gain
