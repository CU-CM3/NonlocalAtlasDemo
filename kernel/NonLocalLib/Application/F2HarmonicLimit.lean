module

public import NonLocalLib.Application.F2HarmonicForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · Removing the truncation in the weak equation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F2.Harmonic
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

open E2.Harnack E3Transfer
open scoped ContDiff Convolution Pointwise
variable {ψ κ : E → ℝ} {z₀ ξ : E}

omit [Nontrivial E]
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem avoid_zero (hi : Integrable f μ) (hz : f 0 = 0) :
    Tendsto (fun ε => ∫ x in (ball (0:E) ε)ᶜ, f x ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ)) := by
  simp_rw [← integral_indicator measurableSet_ball.compl]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall fun _ => (hi.indicator measurableSet_ball.compl).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
    hi.norm ?_
  filter_upwards with x
  by_cases hx : x = 0
  · simp [hx,hz,Set.indicator]
  apply tendsto_const_nhds.congr'
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < dist x 0 :=
    (gt_mem_nhds (dist_pos.mpr hx) : ∀ᶠ ε : ℝ in 𝓝 0, ε < dist x 0).filter_mono nhdsWithin_le_nhds
  filter_upwards [hb] with ε he
  exact (indicator_of_mem (show x ∈ (ball (0:E) ε)ᶜ from not_lt.mpr he.le) f).symm

theorem limit_action (hi : Integrable (action 2 a u η) (μ.prod μ)) :
    Tendsto (truncated μ a u η) (𝓝[>] 0) (𝓝 (∫ z, action 2 a u η z ∂μ.prod μ)) := by
  obtain ⟨hp,he⟩ := packets hi
  have h₀ : (∫ y, packet a u η (0,y) ∂μ) = 0 := by simp [packet]
  have h := avoid_zero hp.integral_prod_left h₀
  rw [← he,integral_prod _ hp]
  simp only [packet,integral_const_mul] at h ⊢
  exact h

end NonLocalLib.Application.F2.Harmonic
