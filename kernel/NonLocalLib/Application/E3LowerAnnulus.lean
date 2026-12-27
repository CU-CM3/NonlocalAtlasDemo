module

public import NonLocalLib.Application.E3LowerThickness
public import NonLocalLib.Application.E3LowerWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Integrating the potential on one annulus
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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

open E4.Bound hiding rad
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


omit [FiniteDimensional ℝ E] [BorelSpace E]
open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

theorem density_measurable (ν : Measure E) [IsFiniteMeasure ν] (o : E) (p σ : ℝ) :
    Measurable (MeasureData.density ν p σ o) := by
  have hm : Monotone (fun t => ν.real (ball o t)) :=
    fun _ _ h => measureReal_mono (ball_subset_ball h)
  exact (((hm.measurable.div (measurable_id.pow_const _)).pow_const _).div measurable_id)

theorem single_shell (hp : 1 < p) (hs : σ < dim E) (hl : 0 < l) (hl' : l ≤ 1)
    (hr : 0 < r) (ν : Measure E) [IsFiniteMeasure ν] (o : E) :
    let F := MeasureData.density ν p σ o
    IntegrableOn F (Ioc (l*(r/4)) (r/4)) volume ∧
      (∫ t in Ioc (l*(r/4)) (r/4), ‖F t‖) ≤ thickness (dim E) p σ l * atom ν p σ o r := by
  intro F
  let S := Ioc (l*(r/4)) (r/4)
  let M := thickness (dim E) p σ l * atom ν p σ o r
  have hr' : 0 < r/4 := by positivity
  have h₀ := mul_pos hl hr'
  have h₁ := mul_le_of_le_one_left hr'.le hl'
  have hM : 0 ≤ M := mul_nonneg (thick_pos _ _ _ hl).le (packet_nn _ _ _ hr' measureReal_nonneg)
  have he : ∀ᵐ t ∂volume.restrict S, ‖F t‖ ≤ M/(r/4) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (density_nn _ _ _ _ (h₀.trans ht.1))]
    exact annulus_point hp hs hl hr' ht.1.le measureReal_nonneg
      (measureReal_mono (ball_subset_ball ht.2))
  have hi : Integrable F (volume.restrict S) :=
    (integrable_const (M/(r/4))).mono' (density_measurable ν o p σ).aestronglyMeasurable he
  refine ⟨hi,(integral_mono_ae hi.norm (integrable_const _) he).trans ?_⟩
  unfold S
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioc,max_eq_left (sub_nonneg.mpr h₁)]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ h₀.le) (by positivity :
    0 ≤ M/(r/4))).trans_eq (mul_div_cancel₀ _ hr'.ne')

end NonLocalLib.Application.E3.Lower
