module

public import NonLocalLib.Application.E3MeasureIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Apply the iteration to a SOLA profile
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


variable [IsFiniteMeasure ν]
theorem Scheme.iterate (d : Scheme μ p σ L) (a₀ : Approximation μ ν Ω p σ L u)
    (hR : 0 < R) (hi : ball o R ⊆ Ω) (h : FiniteW ν p σ o R) :
    Iteration d.l R (globalValue μ p σ u o) (d.budget ν u o) :=
  ⟨hR,d.ratio,d.ratio_lt,fun _ hr => global_nn μ p σ u o hr,fun _ hr => d.nn ν u o hr,
    fun _ hr hr' => d.decrease a₀ hr ((ball_subset_ball hr').trans hi) (h.small hr')⟩

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    [BorelSpace E] in
theorem Scheme.comparable (d : Scheme μ p σ L) (hu : Profile μ p σ u) (o : E) (R : ℝ) :
    ComparableAt d.l R d.C (globalValue μ p σ u o) :=
  fun _ _ hr _ ht ht' => d.near hu hr ht ht' o

theorem Scheme.nearby_mean (d : Scheme μ p σ L) (hu : Profile μ p σ u) (o : E) (R : ℝ) :
    Nearby d.l R (2*d.C) (globalValue μ p σ u o) (ballMean μ u o) := by
  intro r t hr _ ht ht'
  have ht₀ := (mul_pos d.ratio hr).trans_le ht
  have h₀ := (d.scales _ o _ _ (hu.shift d.order (ballMean μ u o r))
    ht₀ ht' ((le_inv_mul_iff₀ d.ratio).mpr ht)).2
  have hh : gauge μ p σ (delta u (ballMean μ u o r)) o t ≤
      d.C*globalValue μ p σ u o r := h₀
  apply remove_height (global_nn μ p σ u o hr)
  intro H hH h₁
  have h₂ := of_gauge d.order.exp ht₀ (hh.trans (mul_le_mul_of_nonneg_left h₁ d.factor.le))
  exact (hu.mean d.order ht₀ (mul_pos d.factor hH) h₂).trans_eq (by ring)

end NonLocalLib.Application.E3.MeasureData
