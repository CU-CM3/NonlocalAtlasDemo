module

public import NonLocalLib.Application.E4GainAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The initial translation bound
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
omit [Nontrivial E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] in
theorem no_jump (hq : 0 < q) (hC : 0 ≤ C) (u : E → ℝ) (μ : Measure E) :
    Mass μ (fun x => |diff u 0 x|^q) C := by
  simp only [diff,add_zero,sub_self,abs_zero,zero_rpow hq.ne']
  exact ⟨integrable_zero _ _ _,by simpa using hC⟩

theorem start (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 0 < p) (hs : 0 < s) :
    Progress μ p s p (s*p) := by
  intro r hr hr'
  have h₀ := avgPrice_pos μ p (s*p)
  refine ⟨avgPrice μ p (s*p),hr,hr',hp,le_rfl,h₀.le,?_⟩
  intro u hu ξ hi
  by_cases hξ : ξ = 0
  · subst ξ; exact no_jump hp (by positivity) _ _
  have ha : 0 ≤ dim E+s*p := add_nonneg (Nat.cast_nonneg _) (by positivity)
  have h := average hp ha hξ hi.le hu.inside.measurable ⟨hu.inside.seminorm,hu.energy⟩
  rwa [mul_one] at h

end NonLocalLib.Application.E4.Gain
