module

public import NonLocalLib.Application.E3LowerStart
public import NonLocalLib.Application.E3LowerCapture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Source bound at unit height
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


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

def UnitMass (μ : Measure E) (p σ L C : ℝ) :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (u f : E → ℝ) (o : E) (R : ℝ),
    Normal μ Ω p σ L K f u o R → Integrable f μ →
    (¬ ∀ᵐ x ∂μ.restrict (ball o (R/2)), 1/2 ≤ u x) →
    R^σ*(∫ x in ball o (R/4), f x ∂μ) ≤ R^(dim E)*C

theorem unit_mass (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p) (hs : 0 < σ)
    (hs' : σ < p) (hl : σ < dim E) (hL : 1 ≤ L) :
    ∃ C > (0:ℝ), UnitMass μ p σ L C := by
  obtain ⟨A,hA,h₀⟩ := low_moment μ hp hs hs' L
  let M := startCost μ p A
  let β := power (dim E) p σ
  let D := spread (unitVol μ) p M
  have hV := unit_pos μ
  have hM : 0 < M := by unfold M startCost;positivity
  have hD := spread_pos hV p hM
  obtain ⟨hb,hb'⟩ := power_range dim_pos hp hs hl
  have h₁ := zero_lt_one.trans_le hL
  have h₂ : 0 < extra μ p σ L M β D :=
    add_pos (mul_pos hV (threshold_pos _ _ hD))
      (mul_pos (slopeCost_pos _ _ _ hV hb hD) (allowance_pos μ hp hb h₁ hM σ))
  refine ⟨_,allowance_pos μ hp hb h₁ h₂ σ,?_⟩
  intro Ω K u f o R h hf ht
  have h₃ := initial_moment hp h h₀ ht
  have h₄ := raise_moment hp hs hs' hl h h₃ hM (D:=D) rfl (β:=β) rfl
  exact capture_bound hp hs hs' hb hb' h hf h₄

#print axioms unit_mass

end NonLocalLib.Application.E3.Lower
