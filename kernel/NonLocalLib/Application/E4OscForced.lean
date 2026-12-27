module

public import NonLocalLib.Application.E1OscCoupled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Local Hölder estimate with an L^q right hand side
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Osc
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

variable {Q : ℝ≥0∞}

-- claim: E4-t3-6@1
/-- Theorem 3.6, with α chosen for (3.1) before q. Gamma spells out
(3.5) in terms of 1/q, including the entire critical range. The constant
in the estimate is fixed before the choice of m, domain, center, source
or solution. It bounds the p-th power of the actual Hölder seminorm
using the two norms, the tail at the enlarged radius, and 1. -/
theorem forced_holder (μ : Measure E) [μ.IsAddHaarMeasure]
    (hp : 2 ≤ p) (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ α > (0:ℝ), Homogeneous μ p (s*p) α ∧
      ∀ Q, Allowed (dim E) (s*p) Q → LocalConclusion μ p (s*p) Q α ∧
      ∀ R d : ℝ, 0 < R → 0 < d → ∃ W > (0:ℝ),
      ∀ γ, Gamma (dim E) (s*p) p (reciprocal Q) γ →
      ∀ (Ω : Set E) (f u : E → ℝ) (o : E), LocalWeak μ Ω p (order E s p) Q f u →
      IsOpen Ω → Ω ≠ univ → closedBall o R ⊆ Ω → d = clearance o R Ω →
      EstimateAt μ p (s*p) Q (beta (dim E) p α γ) W R d u f o := by
  have hp' := one_lt_two.trans_le hp
  have h := zero_lt_one.trans hp'
  obtain ⟨θ,α,C,hc,ht⟩ := theory μ hp' (mul_pos hs.1 h) (mul_lt_of_lt_one_left h hs.2)
  refine ⟨α,hc.power,hc.homogeneous,?_⟩
  intro Q hq
  obtain ⟨M,hh⟩ := ht Q hq
  exact ⟨hh.conclusion,fun _ _ hR hd => hh.estimate hR hd⟩

#print axioms forced_holder

end NonLocalLib.Application.E4.Osc
