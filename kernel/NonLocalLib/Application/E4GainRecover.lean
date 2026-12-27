module

public import NonLocalLib.Application.E4GainDescent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Closing the first-difference induction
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
omit [Nontrivial E] in
theorem Twice.recover (ht : Twice μ p s q D r g C)
    (hs : 0 < s) (hq : 0 < q) (hD : s*q ≤ D) (hD' : D < q)
    (hr : 1/2 < r) (hr' : r < 1) (hg : 0 < g) (hg' : r+2*g < 1) :
    ∃ A, PowerBound μ p s q D r A := by
  obtain ⟨ε,he,htw⟩ := twist_choice hq hD'
  let A := max (radiusCap μ q r/g^D) (twist q ε⁻¹*C/(1-twist q ε*2^D))
  have h₁ : radiusCap μ q r/g^D ≤ A := le_max_left _ _
  have h₂ : twist q ε⁻¹*C/(1-twist q ε*2^D) ≤ A := le_max_right _ _
  have ha := (div_nonneg (cap_nn _ _ _) (rpow_nonneg hg.le _)).trans h₁
  have hb := (div_le_iff₀ (rpow_pos_of_pos hg _)).mp h₁
  have hc := (div_le_iff₀ (sub_pos.mpr htw)).mp h₂
  refine ⟨A,hr,hr',hq,hD,ha,?_⟩
  intro u hu ξ hi
  exact descent ht hq ((mul_pos hs hq).trans_le hD) hr' hg hg' he ha hb
    (by linarith only [hc]) hu hi

theorem Progress.next (h : Progress μ p s q D)
    (hp : 2 ≤ p) (hs : 0 < s) (hs' : s < 1) (hβ : 1 ≤ β)
    (he : p-2+β = q) (hD : d ≤ D/q*β+s*p) (hd : s*(q+1) ≤ d)
    (hd' : d < q+1) : Progress μ p s (q+1) d := by
  intro r hr hr'
  obtain ⟨g,C,hg,hg',_,ht⟩ := second h hp hs hs' hr hr' hβ he hD
  exact ht.recover hs (by linarith) hd hd' hr hr' hg hg'

#print axioms Progress.next

end NonLocalLib.Application.E4.Gain
