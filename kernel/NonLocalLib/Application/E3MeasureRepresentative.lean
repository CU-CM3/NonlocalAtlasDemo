module

public import NonLocalLib.Application.E3MeasureUpper
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Identification of the precise representative almost everywhere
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

theorem closed_open (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) (r : ℝ) :
    closedBall o r =ᵐ[μ] ball o r := by
  have ha : ∀ᵐ y ∂μ, y ∉ sphere o r :=
    ae_iff.mpr (by simp only [not_not,ofPred_mem_eq,Measure.addHaar_sphere])
  filter_upwards [ha] with y hy
  simp only [mem_sphere] at hy
  exact (show dist y o ≤ r ↔ dist y o < r from le_iff_lt_or_eq.trans
    (or_iff_left hy))

theorem Profile.almost (hu : Profile μ p σ u) : value μ u =ᵐ[μ] u := by
  have hf : LocallyIntegrable u μ :=
    fun o => ⟨ball o 1,ball_mem_nhds o one_pos,hu.finite o one_pos⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average μ hf 1] with o ho
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), o ∈ closedBall o (1*r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [one_mul]
    exact mem_closedBall_self (le_of_lt hr)
  have h₀ := ho (fun _ => o) (fun t => t) tendsto_id hh
  have h₁ : Tendsto (ballMean μ u o) (𝓝[>] 0) (𝓝 (u o)) := by
    apply h₀.congr'
    filter_upwards with r
    rw [setAverage_congr (closed_open μ o r),setAverage_eq,ballMean,smul_eq_mul,div_eq_mul_inv,
      mul_comm]
  exact h₁.limUnder_eq

#print axioms Profile.almost

end NonLocalLib.Application.E3.MeasureData
