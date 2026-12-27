module

public import NonLocalLib.Application.E3MeasureSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Finiteness of exterior moments and changes on null sets
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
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

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

omit [NormedSpace ℝ E] in
theorem region_int (ha : 0 < a) (hr : 0 < r)
    (hv : Measurable u) (hu : Integrable (fun y => |u y|^(p-1)) (μ.restrict (ball o R)))
    (ht : Integrable (far p a u o) (μ.restrict (ball o R)ᶜ)) :
    Integrable (far p a u o) (μ.restrict (ball o r)ᶜ) := by
  let B := ball o R
  let F := far p a u o
  let J := fun y => |u y|^(p-1)
  have hm : MeasurableSet B := measurableSet_ball
  have hi : Integrable (Bᶜ.indicator F) μ :=
    (integrable_indicator_iff hm.compl).mpr ht
  have hj : Integrable (B.indicator J) μ :=
    (integrable_indicator_iff hm).mpr hu
  have hle : ∀ y, (ball o r)ᶜ.indicator F y ≤
      Bᶜ.indicator F y + r^(-a)*B.indicator J y := by
    intro y
    have hn : 0 ≤ Bᶜ.indicator F y := indicator_nonneg (fun _ _ => far_nn _ _ _ _ _) _
    have hn' : 0 ≤ B.indicator J y := indicator_nonneg (fun _ _ => by unfold J;positivity) _
    by_cases h : y ∈ (ball o r)ᶜ
    · rw [indicator_of_mem h]
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy]
        exact le_add_of_nonneg_of_le hn (mul_le_mul_of_nonneg_right
          (rpow_le_rpow_of_nonpos hr (dist_out h) (neg_nonpos.mpr ha.le)) (by positivity))
      rw [indicator_of_mem (mem_compl hy)]
      exact le_add_of_nonneg_right (by positivity)
    rw [indicator_of_notMem h]
    positivity
  apply (integrable_indicator_iff measurableSet_ball.compl).mp
  exact (hi.add (hj.const_mul _)).mono_nonneg
    ((show Measurable F by unfold F far radial;fun_prop).indicator
      measurableSet_ball.compl).aestronglyMeasurable
    (Eventually.of_forall (indicator_nonneg fun _ _ => far_nn _ _ _ _ _))
    (Eventually.of_forall hle)

omit [NormedSpace ℝ E] in
theorem outside_eq (p a : ℝ) (hi : Ω ⊆ ball o R) (he : ∀ᵐ y ∂μ, y ∉ Ω → u y = v y) :
    far p a u o =ᵐ[μ.restrict (ball o R)ᶜ] far p a v o := by
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_ball.compl] with y hy hy'
  simp only [far,hy (fun h => hy' (hi h))]

end NonLocalLib.Application.E3.MeasureData
