module

public import NonLocalLib.Application.E3LowerFloor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Nonnegative approximations in Definition 2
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

/-- The properties of the sources used below. Weak convergence is tested
inside the domain, not on the boundary of any particular ball. -/
structure Positive (a₀ : Approximation μ ν Ω p σ L u) : Prop where
  cont : ∀ j, Continuous (a₀.fj j)
  compact : ∀ j, HasCompactSupport (a₀.fj j)
  nn : ∀ j x, 0 ≤ a₀.fj j x
  weak : ∀ ψ : E → ℝ, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    Tendsto (fun j => ∫ x, a₀.fj j x * ψ x ∂μ) atTop (𝓝 (∫ x, ψ x ∂ν))

variable {a₀ : Approximation μ ν Ω p σ L u}

theorem Positive.equation (h : Positive a₀) (ho : Orders μ p σ)
    (hΩ : IsOpen Ω) (j : ℕ) :
    Solution μ Ω p (dim E+σ) (contrast L)
      (frozen p L a₀.kernel a₀.law (a₀.uj j)) (scaledData L (a₀.fj j)) (a₀.uj j) :=
  frozen_equation ho hΩ a₀.weight (a₀.energy j) (a₀.weak j) (h.cont j) (h.compact j)

theorem Positive.start (h : Positive a₀) (ho : Orders μ p σ) (hΩ : IsOpen Ω)
    (hP : 0 < P) (hp₀ : SubHigh μ p σ (contrast L) P)
    (hi : ball o R ⊆ Ω) (hR : 0 < R) (hH : 0 < H)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y)
    (ht : tailSize μ p σ (minus u) o (R/2) ≤ H) (hC : 1 ≤ C)
    (hC' : 2^(p-1)*(2^σ+1) ≤ C^(p-1)) :
    ∀ᶠ j in atTop,
      (∀ᵐ x ∂μ.restrict (ball o (R/2)), -(P*(C*H)) ≤ a₀.uj j x) ∧
      tailSize μ p σ (minus (fun x => a₀.uj j x - -(P*(C*H)))) o (R/2) ≤ C*H := by
  have h₀ := mul_pos (zero_lt_one.trans_le hC) hH
  filter_upwards [start_moment_eventually a₀ ho hR h₀ hn,
    start_tail_eventually a₀ ho hR hH hn ht hC hC'] with j hj hj'
  exact floor_bound ho.exp ho.pos hP hp₀ (h.equation ho hΩ j)
    (fun x => mul_nonneg (mul_self_nonneg _) (h.nn j x)) hi hR h₀ hj hj'

#print axioms Positive.start

end NonLocalLib.Application.E3.Lower
