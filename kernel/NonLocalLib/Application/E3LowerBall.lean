module

public import NonLocalLib.Application.E3LowerApproach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Continuous cutoffs recover the mass of an open ball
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


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

def stepWidth (j : ℕ) : ℝ := 1/(j+1:ℝ)

theorem stepWidth_pos (j : ℕ) : 0 < stepWidth j := by unfold stepWidth;positivity

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem hat_zero (h : Ramp o r g φ) (hx : x ∉ ball o r) : φ x = 0 := by
  by_contra he
  exact hx (h.inside (subset_tsupport φ he))

theorem recover_ball (ν : Measure E) [IsFiniteMeasure ν] (o : E) (r : ℝ) :
    Tendsto (fun j => ∫ x, hat o r (stepWidth j) x ∂ν) atTop (𝓝 (ν.real (ball o r))) := by
  let F := (ball o r).indicator (fun _ => (1:ℝ))
  have he : ν.real (ball o r) = ∫ x, F x ∂ν := by
    unfold F
    rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one]
  rw [he]
  have h := fun j => ramp o r (stepWidth_pos j)
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun j => (h j).cut.meas.aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg ((h j).pos x)]
    exact (h j).top x
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ ball o r
  · have ht : Tendsto stepWidth atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hh := mem_ball.mp hx
    filter_upwards [ht.eventually (gt_mem_nhds (by linarith : 0 < (r-dist x o)/2))] with j hj
    simp only [F,indicator_of_mem hx,(h j).inner x (mem_ball.mpr (by linarith))]
  filter_upwards with j
  simp only [F,indicator_of_notMem hx,hat_zero (h j) hx]

end NonLocalLib.Application.E3.Lower
