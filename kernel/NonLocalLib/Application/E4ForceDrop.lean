module

public import NonLocalLib.Application.E4ForceAllowance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Each increase in the threshold halves the effective radius
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}
def Jump (μ : Measure E) (p L : ℝ) :=
  rowFactor μ*steep p*(2*(smallVolume μ+1)) ≤ smallVolume μ*massRatio (dim E)*L^(p-1)

structure Levels (μ : Measure E) (p σ b F G : ℝ) (B : Set E) (w : E → ℝ) : Prop where
  domain : MeasurableSet B
  finite : μ B ≠ ∞
  meas : Measurable w
  control : ∀ t d : ℝ, 0 ≤ t → 0 < d →
    Space μ p (dim E+σ) (piece B t d w) ∧
    amount μ p σ (piece B t d w) ≤ steep p*d*(F*(mass μ B w t)^(1-b)+G*mass μ B w t)

omit [BorelSpace E] in
theorem Budget.spend (h : Budget p σ (dim E) b δ R F G A)
    (hp : 1 < p) (hr : 0 < r) (hR : r ≤ R) (hm : 0 ≤ m)
    (hc : m ≤ capacity μ r) (hl : 0 < L) (hj : Jump μ p L)
    (hd : d = L*(A*r^δ)) (he : Y ≤ steep p*d*(F*m^(1-b)+G*m)) :
    r^σ*(rowFactor μ*Y) ≤ capacity μ r*massRatio (dim E)*d^p := by
  have h₀ := h.bound hr hR hm hc
  have h₁ := rowFactor_pos μ
  have h₂ := h.pos
  have h₃ := steep_pos p
  have hd' : 0 < d := hd.symm ▸ mul_pos hl (mul_pos h₂ (by positivity))
  have h₄ := mul_le_mul_of_nonneg_left h₀
    (show 0 ≤ rowFactor μ*steep p*d by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hj
    (show 0 ≤ r^(dim E)*(A*r^δ)^(p-1)*d by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he h₁.le)
    (rpow_nonneg hr.le σ)).trans ?_
  rw [cap_eq,split_power hp hd'.le]
  have h₆ : d^(p-1) = L^(p-1)*(A*r^δ)^(p-1) := by
    rw [hd,mul_rpow hl.le (by positivity)]
  rw [h₆]
  linarith only [h₄,h₅]

theorem Levels.drop (hw : Levels μ p σ b F G B w) (h : Budget p σ (dim E) b δ R F G A)
    (hp : 1 < p) (hs : 0 < σ) (hr : 0 < r) (hR : r ≤ R) (ht : 0 ≤ t)
    (hc : mass μ B w t ≤ capacity μ r) (hl : 0 < L) (hj : Jump μ p L)
    (hd : d = L*(A*r^δ)) :
    mass μ B w (t+d) ≤ capacity μ r*massRatio (dim E) := by
  have hd' : 0 < d := hd.symm ▸ mul_pos hl (mul_pos h.pos (by positivity))
  obtain ⟨hu,he⟩ := hw.control t d ht hd'
  have h₁ := advance (zero_lt_one.trans hp) hs hr ht hd' hw.domain hw.finite hw.meas hu hc
  exact le_of_mul_le_mul_right (h₁.trans
    (h.spend hp hr hR ENNReal.toReal_nonneg hc hl hj hd he)) (by positivity)

end NonLocalLib.Application.E4.Force
