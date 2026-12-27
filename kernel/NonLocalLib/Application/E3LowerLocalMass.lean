module

public import NonLocalLib.Application.E3LowerNormalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Source bound at any lower level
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

def LocalMass (μ : Measure E) (p σ L C : ℝ) : Prop :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (u f : E → ℝ) (o : E) (R H : ℝ),
    Solution μ Ω p (dim E+σ) L K f u → Integrable f μ → (∀ x, 0 ≤ f x) →
    ball o R ⊆ Ω → 0 < R → 0 < H → (∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x) →
    R^σ*outside μ p σ (minus u) o R ≤ H^(p-1) →
    (¬ ∀ᵐ x ∂μ.restrict (ball o (R/2)), H/2 ≤ u x) →
    R^σ*(∫ x in ball o (R/4), f x ∂μ) ≤ R^(dim E)*C*H^(p-1)

theorem local_mass (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p) (hs : 0 < σ)
    (hs' : σ < p) (hl : σ < dim E) (hL : 1 ≤ L) :
    ∃ C > (0:ℝ), LocalMass μ p σ L C := by
  obtain ⟨C,hC,hc⟩ := unit_mass μ hp hs hs' hl hL
  refine ⟨C,hC,?_⟩
  intro Ω K u f o R H hu hf hf' hi hR hH hn ht hh
  let v := fun x => u x/H
  have hv : minus v = fun x => minus u x/H := by
    funext x
    rw [minus,minus,clip,clip,← max_div_div_right hH.le,zero_div,neg_div]
  have h₀ : Normal μ Ω p σ L K (fun x => f x/H^(p-1)) v o R := by
    refine ⟨vertical hH hu,hi,hR,hn.mono (fun x hx => div_nonneg hx hH.le),
      ?_,fun x => div_nonneg (hf' x) (by positivity)⟩
    unfold E4.Bound.outside
    rw [hv,vertical_far hH,integral_div,← mul_div_assoc,
      div_le_iff₀ (by positivity),one_mul]
    exact ht
  have h₁ : ¬ ∀ᵐ x ∂μ.restrict (ball o (R/2)), 1/2 ≤ v x := by
    intro h
    apply hh
    filter_upwards [h] with x hx
    have he := (le_div_iff₀ hH).mp hx
    linarith
  have h₂ := hc Ω K v _ o R h₀ (hf.div_const _) h₁
  rw [integral_div,← mul_div_assoc,div_le_iff₀ (by positivity)] at h₂
  exact h₂

#print axioms local_mass

end NonLocalLib.Application.E3.Lower
