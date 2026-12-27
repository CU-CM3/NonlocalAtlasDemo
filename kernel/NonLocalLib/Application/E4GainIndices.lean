module

public import NonLocalLib.Application.E4GainContract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Choosing exponents below both thresholds
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

variable {θ α T₀ M₀ : ℝ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff TestSplit E1.Osc

open E3.Excess

open NonLocalLib.Kernel.ImplicitFlow
variable {x y v w u a₀ a₁ b₀ b₁ z₀ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {g : ℝ}
theorem budget_index (hp : 2 ≤ p) (hg : s ≤ γ)
    (hγ : γ*(p-1) ≤ s*p) (hi : 0 ≤ t) :
    s*p + γ*t + γ ≤ (s*p+γ*t)/(p+t)*(t+2)+ s*p := by
  have hq : 0 < p+t := by linarith
  have hg' : (s*p+γ*t)/(p+t) ≤ γ := by
    rw [div_le_iff₀ hq]
    nlinarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ p by linarith)]
  have hd := div_mul_cancel₀ (s*p+γ*t) hq.ne'
  have h := mul_le_mul_of_nonneg_right hg' (sub_nonneg.mpr hp)
  linarith only [hd,h,hγ]

theorem choose_index (hp : 2 ≤ p) (hs : 0 < s) (hs' : s < 1)
    (hd : δ < min (s*p/(p-1)) 1) :
    ∃ γ, s ≤ γ ∧ δ < γ ∧ γ < 1 ∧ γ*(p-1) ≤ s*p := by
  have hp' : 0 < p-1 := by linarith
  have h₁ : s < s*p/(p-1) := by rw [lt_div_iff₀ hp'];linarith
  obtain ⟨γ,hg,hg'⟩ := exists_between (max_lt (lt_min h₁ hs') hd)
  obtain ⟨h₂,h₃⟩ := max_lt_iff.mp hg
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp hg'
  exact ⟨γ,h₂.le,h₃,h₅,((lt_div_iff₀ hp').mp h₄).le⟩

theorem enough_indices (h : δ < γ) (p s V : ℝ) :
    ∃ i : ℕ, δ*(p+(i:ℝ))+V ≤ s*p + γ*i := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((δ*p+V-s*p)/(γ-δ))
  exact ⟨n,by linarith [(div_lt_iff₀ (sub_pos.mpr h)).mp hn]⟩

end NonLocalLib.Application.E4.Gain
