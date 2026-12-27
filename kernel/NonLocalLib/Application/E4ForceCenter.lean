module

public import NonLocalLib.Application.E4ForceOscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Centering a comparison solution without altering its equation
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

open Gain

theorem Replacement.tested (h : Replacement μ p a B w v) (hp : 1 < p) :
    TestedOn μ p a v B := by
  intro η hη _ ht
  refine ⟨action_integrable hp h.inside hη,h.solves η ⟨hη,?_⟩⟩
  exact Eventually.of_forall (fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hh => hx (ht hh)))

theorem centered (h : Replacement μ p (dim E+σ) (ball o R) w v) (hp : 1 < p)
    (ha : 0 ≤ dim E+σ) (hg : Integrable (gain p (dim E+σ)) μ) (c : ℝ) :
    Space (μ.restrict (ball o R)) p (dim E+σ) (fun x => v x-c) ∧
    Remote μ p (dim E+σ) (fun x => v x-c) ∧
    TestedOn μ p (dim E+σ) (fun x => v x-c) (ball o R) := by
  let _ := finite_ball μ o R
  refine ⟨shift_space (E1.Osc.localize h.inside _) (zero_lt_one.trans hp) c,
    (whole_tail h.inside hp ha hg).shift h.inside.measurable hp hg c,?_⟩
  intro η hη hc ht
  have he : action p (dim E+σ) (fun x => v x-c) η = action p (dim E+σ) v η := by
    funext z
    simp only [action,test,gradient,flux,sub_sub_sub_cancel_right]
  rw [he]
  exact h.tested hp η hη hc ht

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [NormedSpace ℝ E] in
theorem uncenter (h : Flat μ (fun x => v x-c) o r A) : Flat μ v o r A := by
  obtain ⟨b,hb⟩ := h
  refine ⟨c+b,?_⟩
  filter_upwards [hb] with y hy
  rwa [sub_add_eq_sub_sub]

end NonLocalLib.Application.E4.Force
