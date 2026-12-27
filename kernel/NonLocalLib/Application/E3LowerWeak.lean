module

public import NonLocalLib.Application.E3LowerBall
public import NonLocalLib.Application.E3LowerStepMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Passing lower bounds through weak convergence inside the domain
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

def atom (ν : Measure E) (p σ : ℝ) (o : E) (r : ℝ) :=
  packet (dim E) p σ (r/4) (ν.real (ball o (r/4)))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem test_le_mass (hφ : Ramp o r g φ) (hf : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) (hL : 1 ≤ L) :
    (∫ x, f x * φ x ∂μ) ≤ ∫ x in ball o r, scaledData L f x ∂μ := by
  rw [← integral_indicator measurableSet_ball]
  have hi : Integrable ((ball o r).indicator (scaledData L f)) μ :=
    (hf.const_mul (L*L)).indicator measurableSet_ball
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg (hn x) (hφ.pos x)) hi ?_
  filter_upwards with x
  by_cases hx : x ∈ ball o r
  · rw [indicator_of_mem hx]
    exact (mul_le_of_le_one_right (hn x) (hφ.top x)).trans
      (le_mul_of_one_le_left (hn x) (one_le_mul_of_one_le_of_one_le hL hL))
  rw [hat_zero hφ hx,mul_zero,indicator_of_notMem hx]

variable {a₀ : Approximation μ ν Ω p σ L u}

omit [μ.IsAddHaarMeasure] in
theorem Positive.lower [IsFiniteMeasure ν] (h : Positive a₀) (hp : 1 < p)
    (hi : ball o r ⊆ Ω) (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ j in atTop, atom ν p σ o r ≤ quota μ p σ (scaledData L (a₀.fj j)) o r + ε := by
  have hp' := sub_pos.mpr hp
  let F := packet (dim E) p σ (r/4)
  have hc : Continuous F := by unfold F packet; fun_prop (disch := positivity)
  have h₁ := (hc.tendsto _).comp (recover_ball ν o (r/4))
  have h₂ : atom ν p σ o r - ε/2 < F (ν.real (ball o (r/4))) :=
    sub_lt_self _ (half_pos he)
  obtain ⟨i,hi'⟩ := (h₁.eventually (lt_mem_nhds h₂)).exists
  let ψ := hat o (r/4) (stepWidth i)
  have hψ : Ramp o (r/4) (stepWidth i) ψ := ramp _ _ (stepWidth_pos i)
  have hm : Continuous ψ := by unfold ψ hat; fun_prop
  have h₃ := h.weak ψ hm hψ.compact (hψ.inside.trans ((ball_subset_ball
    (by linarith : r/4 ≤ r)).trans hi))
  have h₄ := (hc.tendsto _).comp h₃
  have h₅ : atom ν p σ o r - ε/2 < F (∫ x, ψ x ∂ν) := hi'
  filter_upwards [h₄.eventually (lt_mem_nhds h₅)] with j hj
  have hj' : atom ν p σ o r - ε/2 < F (∫ x, a₀.fj j x*ψ x ∂μ) := hj
  have h₆ := packet_mono (dim E) σ hp (by positivity : 0 < r/4)
    (integral_nonneg fun x => mul_nonneg (h.nn j x) (hψ.pos x))
    (test_le_mass hψ (a₀.density j) (h.nn j) a₀.weight.flux.one)
  have h₇ : atom ν p σ o r - ε/2 < quota μ p σ (scaledData L (a₀.fj j)) o r := hj'.trans_le h₆
  linarith

end NonLocalLib.Application.E3.Lower
