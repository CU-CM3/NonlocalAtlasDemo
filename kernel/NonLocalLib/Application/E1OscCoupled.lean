module

public import NonLocalLib.Application.E1OscInteriorBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The same exponent in the homogeneous and forced estimates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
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

variable {Q : ℝ≥0∞}

def Homogeneous (μ : Measure E) (p σ α : ℝ) : Prop :=
  ∃ A > (0:ℝ), ∀ (Ω Ω' : Set E) (v : E → ℝ), IsOpen Ω →
    Dirichlet μ Ω Ω' p (dim E+σ) 0 v →
    precise μ v =ᵐ[μ.restrict Ω] v ∧ ContinuousOn (precise μ v) Ω ∧
    ∀ (o : E) (R r : ℝ), 0 < R → ball o (2*R) ⊆ Ω → 0 < r → r ≤ R →
      ∀ x ∈ ball o r, ∀ y ∈ ball o r, |precise μ v x-precise μ v y| ≤
        A*(r/R)^α*(average μ p v o (2*R)+tailSize μ p σ v o (R/2))

theorem Family.homogeneous (hc : Family μ p σ 1 θ α C) : Homogeneous μ p σ α := by
  have ht := hc.pos
  have hC := hc.const_pos
  refine ⟨factor θ α C,by unfold factor;positivity,?_⟩
  intro Ω Ω' v hΩ hv
  obtain ⟨he,ht,_⟩ := hc.representative (around_dirichlet hc.exp hc.order hv hΩ)
  refine ⟨he,ht,?_⟩
  intro o R r hR hin hr hr' x hx y hy
  have h₀ := from_dirichlet hc.exp (add_nonneg dim_pos.le hc.order.le) hv hin
  exact hc.decay h₀ (Subset.refl _) hR hr hr' le_rfl (half_le_self hR.le) hx hy

def LocalConclusion (μ : Measure E) (p σ : ℝ) (Q : ℝ≥0∞) (α : ℝ) : Prop :=
  ∀ γ, Gamma (dim E) σ p (reciprocal Q) γ →
    0 < beta (dim E) p α γ ∧
    ∀ (Ω : Set E) (f u : E → ℝ), IsOpen Ω → LocalWeak μ Ω p (dim E+σ) Q f u →
      precise μ u =ᵐ[μ.restrict Ω] u ∧ ContinuousOn (precise μ u) Ω ∧
      Interior Ω (precise μ u) (beta (dim E) p α γ)

theorem Theory.conclusion (hc : Theory μ p σ Q θ α C M) :
    LocalConclusion μ p σ Q α := by
  intro γ hγ
  refine ⟨(hc.rates hγ).1,?_⟩
  intro Ω f u hΩ hu
  have hh := hc.shrinks hγ hu hΩ
  exact ⟨hh.equal,hh.continuous,hc.interior hγ hu hΩ⟩

end NonLocalLib.Application.E1.Osc
