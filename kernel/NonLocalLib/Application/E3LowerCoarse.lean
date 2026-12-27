module

public import NonLocalLib.Application.E3LowerLocalMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · One-sided boundedness in a smaller ball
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

theorem one_side (h : Scheme μ p σ (cost μ p σ L 1) D Z)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hf₀ : ∀ x, f x ≤ 0)
    (hin : ball o R ⊆ Ω) (hR : 0 < R) (hH : 0 < H)
    (hτ : 1/2 ≤ τ) (ht : τ < 1) (hD : 4/(1-τ) ≤ D)
    (hJ : moment μ (ball o R) p 0 u ≤ unit μ p Z D * R^(dim E) * H^p)
    (hT : R^σ * outer μ p σ u o (R/2) ≤ H^(p-1)) :
    ∀ᵐ x ∂μ.restrict (ball o (τ*R)), u x ≤ H := by
  have hg : dim E*0 < σ := by simpa using hs
  obtain ⟨P,hP,hf⟩ := h.forcing hp zero_le_one hg
  have hc := sub_budget hu hf₀ hp hs hs' hin hR hH (T₀ := 1) (by simpa using hT)
  have hi := hu.inside o R hin
  have hp' := zero_lt_one.trans hp
  exact h.integrate hp hs hs' zero_le_one hg
    (cost_nn μ hp' σ (zero_le_one.trans hu.contrast) zero_le_one) hR hH hi hc
    measurable_const (null_source _ _) hτ ht hD (hf R H 0 hR hH le_rfl (by rw [mul_zero];positivity))
    hJ

theorem sub_coarse (h : Scheme μ p σ (cost μ p σ L 1) D Z) (hD : 32 ≤ D)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hf : ∀ x, f x ≤ 0)
    (hin : ball o (2*R) ⊆ Ω) (hR : 0 < R) :
    ∃ H : ℝ, ∀ᵐ x ∂μ.restrict (ball o (3*R/2)), clip (u x) ≤ H := by
  obtain ⟨C,hC,h₁,h₂⟩ := choose_height μ hp h.pos Z σ
  have hC' := zero_lt_one.trans_le hC
  let H := max 1 (C*(average μ p u o (2*R) + tailSize μ p σ u o R))
  have hm := avg_nn μ p u o (2*R)
  have ht := tail_nn μ p σ u o hR
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hJ : C * average μ p u o (2*R) ≤ H :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) hC'.le).trans (le_max_right _ _)
  have hT : C * tailSize μ p σ u o R ≤ H :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm) hC'.le).trans (le_max_right _ _)
  have hR' : 0 < 2*R := by positivity
  have ha := start_average (zero_lt_one.trans hp) hR' hC' h₁ h.pos hJ
  have hb := start_tail hp hs hR le_rfl (by linarith : 2*R ≤ 4*R) hR' hC' h₂ hu.tail hT
  have hc := one_side h hp hs hs' hu hf hin hR' hH (by norm_num : (1:ℝ)/2 ≤ 3/4) (by norm_num)
    (by norm_num;linarith) ((moment_le_full (zero_lt_one.trans hp) le_rfl le_rfl
      (hu.inside _ _ hin)).trans ha) (by
        rw [show 2*R/2 = R by ring]
        exact (mul_le_mul_of_nonneg_left (outer_le hp hu.measurable hu.tail o hR)
          (by positivity)).trans hb)
  rw [show (3:ℝ)/4*(2*R) = 3*R/2 by ring] at hc
  exact ⟨H,hc.mono fun x hx => max_le hx hH.le⟩

end NonLocalLib.Application.E3.Lower
