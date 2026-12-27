module

public import NonLocalLib.Application.E1OscEffective
public import NonLocalLib.Application.E1OscInfimum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Oscillation controlled by the optimized first moment
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Osc
open NonLocalLib.Application.E1.Osc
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

-- claim: E3-t2-3@1
/-- Theorem 2.3 for the weak equation (1.30), with (1.3) and (1.4).
For each k only local Sobolev membership and the tail of v−k are used.
In particular no global L^p condition on a nonzero constant is imposed.
The infimum is over all real constants, with no minimizer assumed. -/
theorem optimal_oscillation (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : s ∈ Ioo (0:ℝ) 1) (L : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α < s*p/max 1 (p-1) ∧ 0 < C ∧
      ∀ (Ω : Set E) (K : E → E → ℝ) (Φ : ℝ → ℝ) (v : E → ℝ),
        IsOpen Ω → Space μ p (order E s p) v →
        EffectiveWeight.Law Φ p L → Continuous Φ →
        Measurable (fun z : E × E => K z.1 z.2) → Bounds (order E s p) L K →
        Distributional μ Ω K Φ v →
        precise μ v =ᵐ[μ.restrict Ω] v ∧ ContinuousOn (precise μ v) Ω ∧
        Interior Ω (precise μ v) α ∧
        ∀ (o : E) (R r : ℝ), 0 < R → ball o (2*R) ⊆ Ω → 0 < r → r ≤ R →
          ∀ x ∈ ball o r, ∀ y ∈ ball o r, |precise μ v x-precise μ v y| ≤
            C*(r/R)^α*minimalCost μ p (s*p) v o R := by
  have h := zero_lt_one.trans hp
  have hs₀ := mul_pos hs.1 h
  have hs₁ := mul_lt_of_lt_one_left h hs.2
  have hL : 0 ≤ contrast L := mul_self_nonneg _
  obtain ⟨θ,α,C,hc⟩ := choose_family μ hp hs₀ hs₁ hL
  obtain ⟨D,hD,hd⟩ := from_first μ hp hs₀ hs₁ (contrast L)
  have ht := hc.pos
  refine ⟨α,E1.Osc.factor θ α D,hc.power,cap_max hc.cap hp hs₀,by unfold E1.Osc.factor;positivity,?_⟩
  intro Ω K Φ v hΩ hu hl hΦ hm hb hw
  have h₀ := from_law hp hs₀ hs₁ hΩ hu hl hΦ hm hb hw
  obtain ⟨he,ht,hi⟩ := hc.representative (around_of_open h₀ hΩ)
  refine ⟨he,ht,hi,?_⟩
  intro o R r hR hin hr hr' x hx y hy
  exact hc.optimal hd hD h₀ hin hR hr hr' hx hy

#print axioms optimal_oscillation

end NonLocalLib.Application.E3.Osc
