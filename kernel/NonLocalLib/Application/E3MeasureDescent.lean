module

public import NonLocalLib.Application.E3MeasureScheme
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Pay for each excess by a telescoping difference
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


variable [IsFiniteMeasure ν]
omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem Scheme.quarter (d : Scheme μ p σ L) (a₀ : Approximation μ ν Ω p σ L u)
    (hr : 0 < r) (hi : ball o r ⊆ Ω) (h : FiniteW ν p σ o r) :
    globalValue μ p σ u o (d.l*r/4) ≤ (1/2)*globalValue μ p σ u o (r/4) +
      d.fee*(wolff ν p σ o r-wolff ν p σ o (d.l*r)) := by
  have hr₀ : 0 < r/4 := by positivity
  have h₀ := d.recurs ν Ω u o _ a₀ hr₀ ((ball_subset_ball (by linarith : r/4 ≤ r)).trans hi)
  have h₁ := charge_le d.order.exp d.order.pos hr₀
    (show FiniteW ν p σ o (4*(r/4)) by rw [show 4*(r/4) = r by ring];exact h) d.ratio d.small
  rw [show 4*(r/4) = r by ring] at h₁
  rw [← mul_div_assoc] at h₀
  exact h₀.trans (add_le_add_right ((mul_le_mul_of_nonneg_left h₁ d.price.le).trans_eq
    (mul_assoc _ _ _).symm) _)

theorem Scheme.decrease (d : Scheme μ p σ L) (a₀ : Approximation μ ν Ω p σ L u)
    (hr : 0 < r) (hi : ball o r ⊆ Ω) (h : FiniteW ν p σ o r) :
    globalValue μ p σ u o r + d.budget ν u o (d.l*r) ≤ d.budget ν u o r := by
  have h₁ := d.quarter a₀ hr hi h
  have h₂ := (d.scales u o (r/4) (d.l*r) (a₀.profile d.order) (mul_pos d.ratio hr)
    (by nlinarith [d.small]) (by rw [inv_mul_cancel_left₀ d.ratio.ne'];linarith)).1
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left h₁ d.factor.le,h₂]

#print axioms Scheme.decrease

end NonLocalLib.Application.E3.MeasureData
