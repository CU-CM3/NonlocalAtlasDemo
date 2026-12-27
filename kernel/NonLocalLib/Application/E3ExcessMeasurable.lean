module

public import NonLocalLib.Application.E3ExcessVariable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Measurability of the mean-centered excess and tail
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

omit [Nontrivial E] in
theorem variable_tail (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) (p σ : ℝ)
    (hu : Measurable u) :
    Measurable (fun t => tailSize μ p σ (delta u (ballMean μ u o t)) o t) := by
  have h : MeasurableSet {z : ℝ × E | z.2 ∈ ball o z.1} :=
    measurableSet_lt (measurable_snd.dist measurable_const) measurable_fst
  have hm := variable_mean μ o hu
  have h₀ : Measurable (fun t => outside μ p σ (delta u (ballMean μ u o t)) o t) := by
    apply variable_integral μ (fun t => (ball o t)ᶜ) h.compl
      (fun _ => measurableSet_ball.compl)
    unfold far radial delta
    fun_prop
  exact ((measurable_id.pow_const σ).mul h₀).pow_const _

omit [Nontrivial E] in
theorem global_measurable (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) (p σ : ℝ)
    (hu : Measurable u) :
    Measurable (globalValue μ p σ u o) := by
  have hm := variable_mean μ o hu
  have h := variable_ball μ o
    (fun t y => |delta u (ballMean μ u o t) y|^(expo p)) (by unfold delta;fun_prop)
  exact (((h.div (variable_volume μ o)).pow_const ((expo p)⁻¹))).add (variable_tail μ o p σ hu)

end NonLocalLib.Application.E3.Excess
