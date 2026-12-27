module

public import NonLocalLib.Application.E3LowerAdvance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Single step with the tail error carried forward
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

def penalty (N p σ C : ℝ) := 4*rootCost N p σ C

def floorTail (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (R m : ℝ) :=
  tailSize μ p σ (minus (fun x => u x-m)) o R

theorem Pricing.step (h : Pricing μ p σ L l C A) (hR : 0 < R)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hf : Integrable f μ) (hf' : ∀ x, 0 ≤ f x)
    (hi : ball o R ⊆ Ω) (hm : ∀ᵐ x ∂μ.restrict (ball o R), m ≤ u x) :
    let P := penalty (dim E) p σ C
    ∃ m' : ℝ, m ≤ m' ∧ (∀ᵐ x ∂μ.restrict (ball o (l*R)), m' ≤ u x) ∧
      quota μ p σ f o R + P*floorTail μ p σ u o (l*R) m' ≤
        P*floorTail μ p σ u o R m + P*(1+A)*(m'-m) := by
  intro P
  have hp := h.orders.exp
  have hg := h.orders.integrable
  have hv := hu.shift hp hg m
  let v := fun x => u x-m
  have hn : ∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ v x := hm.mono fun _ hx => sub_nonneg.mpr hx
  obtain ⟨d,hd,hd',he⟩ := mass_increment hp h.localBound h.cost hv hf hf' hi hR hn
  have hl := h.ratio.1
  have hl' := h.ratio.2.1
  have h₁ := step_tail_power hp hR hl (by linarith) (opposite_remote hp hv) hg hn hd
  have h₂ := improve_tail hp h.ratio h.extra h.tail (tail_nn _ _ _ _ _ hR) hd h₁
  have h₃ : (fun y => (u y-m)-d) = (fun y => u y-(m+d)) := by funext y;ring
  rw [h₃] at h₂
  refine ⟨m+d,le_add_of_nonneg_right hd,?_,?_⟩
  · have h₄ : l*R ≤ R/2 := by nlinarith [h.ratio.2.1]
    exact ae_mono (Measure.restrict_mono (ball_subset_ball h₄) le_rfl)
      (hd'.mono fun _ hx => by linarith)
  have h₅ := mul_le_mul_of_nonneg_left h₂ (rootCost_pos (dim E) p σ h.cost).le
  unfold P penalty floorTail
  linarith only [he,h₅]

end NonLocalLib.Application.E3.Lower
