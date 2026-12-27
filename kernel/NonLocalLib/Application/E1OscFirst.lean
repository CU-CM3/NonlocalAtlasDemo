module

public import NonLocalLib.Application.E1OscNormalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Interior Hölder continuity and oscillation decay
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

-- claim: E1-t1-2@1
/-- Theorem 1.2 (2016). Use Euclidean space with Lebesgue measure. Pairwise
bounds on the continuous representative express oscillation on the open ball.
Only compactly supported nonnegative tests are needed from the equation,
and symmetry of the kernel is not needed in this proof. -/
theorem oscillation (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : s ∈ Ioo (0:ℝ) 1) (hl : 0 < l) (hL : l ≤ L) :
    ∃ α C : ℝ, 0 < α ∧ α < s*p/(p-1) ∧ 0 < C ∧
      ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ), IsOpen Ω →
        Space μ p (order E s p) u → Weak μ Ω p (order E s p) K u →
        Measurable (fun z : E × E => K z.1 z.2) → (∀ x y, 0 ≤ K x y) →
        (∀ᵐ z ∂μ.prod μ, l ≤ K z.1 z.2 * ‖z.1-z.2‖^(order E s p) ∧
          K z.1 z.2 * ‖z.1-z.2‖^(order E s p) ≤ L) →
        precise μ u =ᵐ[μ.restrict Ω] u ∧ ContinuousOn (precise μ u) Ω ∧
        Interior Ω (precise μ u) α ∧
        ∀ (o : E) (R r : ℝ), 0 < R → ball o (2*R) ⊆ Ω → 0 < r → r ≤ R →
          ∀ x ∈ ball o r, ∀ y ∈ ball o r, |precise μ u x-precise μ u y| ≤
            C*(r/R)^α*(average μ p u o (2*R)+tailSize μ p (s*p) u o R) := by
  have h := zero_lt_one.trans hp
  have hs₀ := mul_pos hs.1 h
  have hs₁ := mul_lt_of_lt_one_left h hs.2
  obtain ⟨θ,α,C,hc⟩ := choose_family μ hp hs₀ hs₁ (div_nonneg (hl.le.trans hL) hl.le)
  have ht := hc.pos
  have hC := hc.const_pos
  refine ⟨α,factor θ α C,hc.power,
    hc.cap.trans (div_lt_div_of_pos_left hs₀ (sub_pos.mpr hp) (by linarith)),
    by unfold factor;positivity,?_⟩
  intro Ω K u hΩ hu hw hm hn hb
  have h₀ := normalize hp hs₀ hs₁ hl hL hu hw hm hn hb
  obtain ⟨he,ht,hi⟩ := hc.representative (around_of_open h₀ hΩ)
  refine ⟨he,ht,hi,?_⟩
  intro o R r hR hin hr hr' x hx y hy
  exact hc.decay h₀ hin hR hr hr' (half_le_self hR.le) le_rfl hx hy

#print axioms oscillation

end NonLocalLib.Application.E1.Osc
