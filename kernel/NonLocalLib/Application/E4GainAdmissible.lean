module

public import NonLocalLib.Application.E4GainSuperposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The compact test built from translated values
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

omit [Nontrivial E]
def probe (β : ℝ) (u v φ : E → ℝ) (x : E) :=
  pressure β (u x-v x)*φ x^2

theorem probe_space (hp : 1 < p) (hβ : 1 ≤ β)
    (hu : Space (μ.restrict (ball o r)) p a u) (hv : Space (μ.restrict (ball o r)) p a v)
    (hb : ∀ᵐ x ∂μ.restrict (ball o r), |u x| ≤ 1) (hc : ∀ᵐ x ∂μ.restrict (ball o r), |v x| ≤ 1)
    (hφ : Ramp o r g φ) (hg : Integrable (gain p a) μ) :
    Space μ p a (probe β u v φ) ∧ HasCompactSupport (probe β u v φ) ∧
      tsupport (probe β u v φ) ⊆ ball o r := by
  have ht : tsupport (probe β u v φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    apply subset_tsupport
    intro he
    apply hx
    change φ x = 0 at he
    simp [probe,he]
  refine ⟨?_,IsCompact.of_isClosed_subset hφ.compact (isClosed_tsupport _) ht,ht.trans hφ.inside⟩
  have h₀ : Space (μ.restrict (ball o r)) p a (fun x => u x-v x) := by
    have he : E1Variation.line u v (-1) = fun x => u x-v x := by
      funext x
      simp [E1Variation.line,sub_eq_add_neg]
    rw [← he]
    exact E1Variation.line_mem hp hu hv _
  have hn : ∀ᵐ x ∂μ.restrict (ball o r), |u x-v x| ≤ 2 := by
    filter_upwards [hb,hc] with x hx hy
    exact (abs_sub _ _).trans (by linarith)
  have hf := pressure_space (zero_lt_one.trans hp) hβ h₀ (by norm_num) hn
  have h := extend_product (zero_lt_one.trans hp) (hφ.cut.power (by norm_num : (1:ℝ)<2))
    measurableSet_ball hf hg
  simp only [rpow_two] at h
  exact h

#print axioms probe_space

end NonLocalLib.Application.E4.Gain
