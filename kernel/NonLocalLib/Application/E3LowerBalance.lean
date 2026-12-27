module

public import NonLocalLib.Application.E3LowerFrozen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · One-sided balance discarding only a nonpositive source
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
theorem sub_balance (hp : 1 < p) (hk : 0 ≤ k) (ht : k ≤ t)
    (hd : 1 ≤ d) (hR : 0 < R) (hr : r ≤ R) (hr' : R/2 ≤ r)
    (hc : Ramp o r (R/d) φ)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hf : ∀ x, f x ≤ 0)
    (ha : 0 ≤ dim E+σ) (hV : 0 < V) (hm : MeasurableSet S) (hS : S ⊆ (ball o r)ᶜ)
    (hs : S ⊆ ball o (2*R)) (hlow : ∀ y ∈ S, u y ≤ -V)
    (hin : ball o r ⊆ Ω) (hgain : Integrable (gain p (dim E+σ)) μ) :
    let a := dim E+σ
    let ν := μ.restrict (ball o r)
    let w := multiplier p (above u t) φ
    let W := ∫ x, w x ∂ν
    amount ν p σ (product (above u t) φ) +
        sourceCoeff p * credit p a R V * W * μ.real S ≤
      2^p * (2 * loss a L d * W * outer μ p σ u o r +
        L * debt μ p σ (R/d) * moment μ (ball o r) p k u) := by
  let _ := finite_ball μ o r
  have hg := div_pos hR (zero_lt_one.trans_le hd)
  have ht' := hk.trans ht
  have hw := (test_space hp ht' hg hc (hu.inside _ _ hin) hgain).2
  obtain ⟨hi,hj,he⟩ := hu.divide hp ht' hg hc hin hgain
  have him := space_integrable hw hp
  have h₁ := cross_measure hp ht' hd hR hr hr' hc hu ha hV hm hS hs hlow him hj
  have h₂ := inside_bound hp hk ht hg hc (hu.inside _ _ hin) hgain
    (zero_le_one.trans hu.contrast) hu.elliptic hi
  have h₃ := he.trans_le (integral_nonpos fun x =>
    mul_nonpos_of_nonpos_of_nonneg (hf x) (mul_nonneg (nonneg _) (rpow_nonneg (hc.pos x) _)))
  have h₀ : 0 < (2:ℝ)^p := by positivity
  dsimp only [sourceCoeff] at h₁ h₂ ⊢
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ h₀.le,mul_le_mul_of_nonneg_left h₃ h₀.le]

end NonLocalLib.Application.E3.Lower
