module

public import NonLocalLib.Application.E4GainOptimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Theorem 4.2 and estimate (4.19)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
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

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}
-- claim: E4-t4-2@1
/-- Theorem 4.2, including the estimate (4.19). We first established the
larger range in Theorem 5.2 directly by iterating translation moments,
so this specialization has no dependency on an assumed regularity gain. -/
theorem below_order_holder (μ : Measure E) [μ.IsAddHaarMeasure]
    (hp : 2 ≤ p) (hs : s ∈ Ioo (0:ℝ) 1) (hd : δ ∈ Ioo (0:ℝ) s) :
    ∃ L > (0:ℝ), ∀ Ω : Set E, IsOpen Ω → ∀ u : E → ℝ,
      LocalWeak μ Ω p (dim E+s*p) ∞ 0 u →
      precise μ u =ᵐ[μ.restrict Ω] u ∧ ContinuousOn (precise μ u) Ω ∧
      Interior Ω (precise μ u) δ ∧
      ∀ (o : E) (R : ℝ), 0 < R → closedBall o (2*R) ⊆ Ω →
        eLpNorm u ∞ (μ.restrict (ball o R)) ≠ ∞ ∧
        HolderOn (precise μ u) (ball o (R/2)) δ
          (L/R^δ*(normOn μ u o R ∞ + R^(s-dim E/p)*frac μ p s u o R +
            tailSize μ p (s*p) u o R)) ∧
        BddAbove (quotients (precise μ u) (ball o (R/2)) δ) ∧
        seminorm (precise μ u) (ball o (R/2)) δ ≤
          L/R^δ*(normOn μ u o R ∞ + R^(s-dim E/p)*frac μ p s u o R +
            tailSize μ p (s*p) u o R) := by
  have h : s < s*p/(p-1) := by
    rw [lt_div_iff₀ (by linarith : 0 < p-1)]
    linarith [hs.1]
  exact higher_holder μ hp hs ⟨hd.1,hd.2.trans (lt_min h hs.2)⟩

#print axioms below_order_holder

end NonLocalLib.Application.E4.Gain
