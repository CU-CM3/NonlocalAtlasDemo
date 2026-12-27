module

public import NonLocalLib.Application.E4GainIndices
public import NonLocalLib.Application.E4GainRecover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Arbitrarily high moments at the admissible rates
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
theorem iterate (μ : Measure E) [μ.IsAddHaarMeasure]
    (hp : 2 ≤ p) (hs : 0 < s) (hs' : s < 1) (hg : s ≤ γ)
    (hg' : γ < 1) (hγ : γ*(p-1) ≤ s*p) (i : ℕ) :
    Progress μ p s (p+i) (s*p + γ*i) := by
  have hp' : 0 < p := by linarith
  induction i with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,add_zero]
    intro r hr hr'
    exact start μ hp' hs hr hr'
  | succ i ih =>
    rw [Nat.cast_succ,← add_assoc,mul_add,mul_one,← add_assoc]
    have hi := Nat.cast_nonneg (α:=ℝ) i
    apply ih.next hp hs hs' (β := i+2) (by linarith) (by ring)
      (budget_index hp hg hγ hi)
    · linarith [mul_le_mul_of_nonneg_right hg hi]
    linarith [mul_lt_of_lt_one_left hp' hs',mul_le_of_le_one_left hi hg'.le]

theorem arbitrary (μ : Measure E) [μ.IsAddHaarMeasure]
    (hp : 2 ≤ p) (hs : 0 < s) (hs' : s < 1)
    (hd : δ < min (s*p/(p-1)) 1) (Y : ℝ) :
    ∃ q D C : ℝ, δ*q + Y ≤ D ∧ PowerBound μ p s q D (3/4) C := by
  obtain ⟨γ,hg,hg',hγ,hγ'⟩ := choose_index hp hs hs' hd
  obtain ⟨n,hn⟩ := enough_indices hg' p s Y
  obtain ⟨C,hC⟩ := iterate μ hp hs hs' hg hγ hγ' n (r:=3/4) (by norm_num) (by norm_num)
  exact ⟨_,_,C,hn,hC⟩

#print axioms arbitrary

end NonLocalLib.Application.E4.Gain
