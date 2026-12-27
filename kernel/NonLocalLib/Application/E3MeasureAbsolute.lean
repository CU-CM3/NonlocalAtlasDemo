module

public import NonLocalLib.Application.E3MeasureDini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Mean absolute deviations from an arbitrary value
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

theorem Profile.first_bound (hu : Profile μ p σ u)
    (hr : 0 < r) (o : E) :
    firstMean μ u o r ≤ 2 * average μ (expo p) u o r := by
  apply remove_height (avg_nn μ (expo p) u o r)
  intro H hH hh
  have h := Moment.of_average hu.measurable (hu.localQ o r hr) hr (expo_pos p) hh
  exact (div_le_iff₀ (vol_pos μ o hr)).mpr ((h.first hH (expo_one p)).2.trans_eq (by ring))

theorem Profile.deviation (hu : Profile μ p σ u) (ho : Orders μ p σ)
    (hr : 0 < r) (o : E) (c : ℝ) :
    firstMean μ (delta u c) o r ≤ 2 * globalValue μ p σ u o r + |ballMean μ u o r-c| := by
  let b := ballMean μ u o r
  let _ := finite_ball μ o r
  have hv := hu.shift ho b
  have hi := (hv.finite o hr).abs
  have hh := integral_mono_of_nonneg
    (f := fun x => |delta u c x|) (Eventually.of_forall fun _ => abs_nonneg _)
    (hi.add (integrable_const |b-c|)) (Eventually.of_forall fun x => abs_sub_le (u x) b c)
  simp only [Pi.add_apply] at hh
  rw [integral_add hi (integrable_const _),setIntegral_const,smul_eq_mul] at hh
  refine (div_le_div_of_nonneg_right hh (vol_pos μ o hr).le).trans ?_
  rw [add_div,mul_div_cancel_left₀ _ (vol_pos μ o hr).ne']
  exact add_le_add_left ((hv.first_bound hr o).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (tail_nn μ p σ _ _ hr))
      (by norm_num : (0:ℝ) ≤ 2))) _

theorem Profile.lebesgue (hu : Profile μ p σ u) (ho : Orders μ p σ)
    (hm : Tendsto (ballMean μ u o) (𝓝[>] 0) (𝓝 c))
    (he : Tendsto (globalValue μ p σ u o) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (firstMean μ (delta u c) o) (𝓝[>] 0) (𝓝 0) := by
  have h := (he.const_mul 2).add (hm.sub_const c).abs
  rw [sub_self,abs_zero,mul_zero,add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => first_nn _ _ _ _)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hu.deviation ho hr o c

end NonLocalLib.Application.E3.MeasureData
