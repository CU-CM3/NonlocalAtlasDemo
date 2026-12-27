module

public import NonLocalLib.Application.E3MeasureSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The approximation hypotheses used from Definition 2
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

/-- Local strong L^q convergence, expressed with real integrals and their finiteness. -/
structure LocalLimit (μ : Measure E) (q : ℝ) (u : E → ℝ) (uj : ℕ → E → ℝ) : Prop where
  measurable : Measurable u
  member : ∀ o r, 0 < r → Integrable (fun x => |u x|^q) (μ.restrict (ball o r))
  finite : ∀ j o r, 0 < r →
    Integrable (fun x => |(uj j-u) x|^q) (μ.restrict (ball o r))
  conv : ∀ o r, 0 < r → Tendsto
    (fun j => ∫ x in ball o r, |(uj j-u) x|^q ∂μ) atTop (𝓝 0)

/-- Sufficient part of the SOLA definition. Here μ is spatial volume and ν is the
total variation of the datum. The mass bound only uses the weaker open double ball
consequence of (1.21). No weak equation or energy of the limiting u is assumed. -/
structure Approximation (μ ν : Measure E) (Ω : Set E) (p σ L : ℝ) (u : E → ℝ) where
  q : ℝ
  kernel : E → E → ℝ
  law : ℝ → ℝ
  ext : E → ℝ
  gj : ℕ → E → ℝ
  uj : ℕ → E → ℝ
  fj : ℕ → E → ℝ
  order : expo p ≤ q
  bounded : Bornology.IsBounded Ω
  weight : Law p (dim E+σ) L kernel law
  energy : ∀ j, Space μ p (dim E+σ) (uj j)
  density : ∀ j, Integrable (fj j) μ
  weak : ∀ j, SmoothData μ Ω kernel law (uj j) (fj j)
  upper : ∀ o r, 0 < r → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j in atTop, loadOn μ (fj j) o r ≤ ν.real (ball o (2*r)) + ε
  strong : LocalLimit μ q u uj
  exterior : ∀ᵐ y ∂μ, y ∉ Ω → u y = ext y
  prescribed : ∀ j, ∀ᵐ y ∂μ, y ∉ Ω → uj j y = gj j y
  tail : Remote μ p (dim E+σ) ext
  outer : ∀ o r, 0 < r → Tendsto (fun j => tailSize μ p σ (gj j-ext) o r) atTop (𝓝 0)

end NonLocalLib.Application.E3.MeasureData
