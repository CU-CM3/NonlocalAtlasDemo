module

public import NonLocalLib.Application.E3LowerAllowance
public import NonLocalLib.Application.E3LowerAbsolute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Applying a weighted test at a normalized lower level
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

def Lift (μ : Measure E) (u : E → ℝ) (o : E) (R r q A : ℝ) : Prop :=
  IntegrableOn (fun x => level (u x)^q) (ball o r) μ ∧ lifted μ u o r q ≤ R^(dim E)*A

structure Normal (μ : Measure E) (Ω : Set E) (p σ L : ℝ)
    (K : E → E → ℝ) (f u : E → ℝ) (o : E) (R : ℝ) : Prop where
  sol : Solution μ Ω p (dim E+σ) L K f u
  inside : ball o R ⊆ Ω
  radius : 0 < R
  sign : ∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x
  tail : R^σ*outside μ p σ (minus u) o R ≤ 1
  source : ∀ x, 0 ≤ f x

theorem tally (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p) (hb : 0 < β) (hb' : β ≤ 1)
    (hd : Dual β c d) (hr : r ≤ R) (hφ : Ramp o r (R/8) φ)
    (h : Normal μ Ω p σ L K₀ f u o R) (hm : Lift μ u o R r ((1+d)*(p-1)) A) :
    let F := work p β c K₀ u φ
    Integrable F (μ.prod μ) ∧
    (∫ z, F z ∂μ.prod μ) = ∫ x, f x * probe p β c u φ x ∂μ ∧
    R^σ*(∫ z, |F z| ∂μ.prod μ) ≤ R^(dim E)*allowance μ p σ L β A := by
  have hg : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  have ha : 0 ≤ dim E+σ := by unfold dim; positivity
  have hL := zero_le_one.trans h.sol.contrast
  obtain ⟨h₁,h₂⟩ := bill_bound hp hb hL h.radius hr hg hm.1 hm.2
    (opposite_remote hp h.sol) h.tail
  obtain ⟨h₃,h₄,h₅⟩ := absolute_bound hp hb hb' hd ha h.radius hr hφ h.sign h.sol
    h.inside h.source hg h₁
  exact ⟨h₃,h₄,(mul_le_mul_of_nonneg_left h₅ (rpow_nonneg h.radius.le _)).trans h₂⟩

end NonLocalLib.Application.E3.Lower
