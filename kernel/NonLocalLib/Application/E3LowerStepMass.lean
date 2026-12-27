module

public import NonLocalLib.Application.E3LowerRatioChoice
public import NonLocalLib.Application.E3LowerTailStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Dimensionless mass on a quarter ball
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

def quota (μ : Measure E) (p σ : ℝ) (f : E → ℝ) (o : E) (R : ℝ) :=
  packet (dim E) p σ (R/4) (∫ x in ball o (R/4), f x ∂μ)

def rootCost (N p σ C : ℝ) := (4^(N-σ)*C)^((p-1)⁻¹)

theorem rootCost_pos (N p σ : ℝ) (hC : 0 < C) : 0 < rootCost N p σ C := by
  unfold rootCost
  positivity

theorem packet_estimate (hp : 1 < p) (hR : 0 < R) (hH : 0 < H)
    (hF : 0 ≤ F) (hC : 0 < C) (h : R^σ*F ≤ R^N*C*H^(p-1)) :
    packet N p σ (R/4) F ≤ rootCost N p σ C*H := by
  have hp' := sub_pos.mpr hp
  have h₀ : F/(R/4)^(N-σ) ≤ 4^(N-σ)*C*H^(p-1) := by
    rw [div_rpow hR.le (by norm_num : (0:ℝ) ≤ 4),rpow_sub hR]
    field_simp
    linarith
  refine (rpow_le_rpow (by positivity) h₀ (inv_pos.mpr hp').le).trans_eq ?_
  rw [mul_rpow (by positivity) (by positivity),rpow_rpow_inv hH.le hp'.ne']
  rfl

omit [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem capture_quota (hp : 1 < p) (hc : LocalMass μ p σ L C) (hC : 0 < C)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hf : Integrable f μ) (hf' : ∀ x, 0 ≤ f x)
    (hi : ball o R ⊆ Ω) (hR : 0 < R) (hH : 0 < H)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y)
    (ht : tailSize μ p σ (minus u) o R ≤ H)
    (hl : ¬ ∀ᵐ y ∂μ.restrict (ball o (R/2)), H/2 ≤ u y) :
    quota μ p σ f o R ≤ rootCost (dim E) p σ C*H := by
  have h₀ := rpow_le_rpow (tail_nn _ _ _ _ _ hR) ht (sub_nonneg.mpr hp.le)
  rw [tail_power hp hR] at h₀
  exact packet_estimate hp hR hH (integral_nonneg hf') hC
    (hc Ω K₀ u f o R H hu hf hf' hi hR hH hn h₀ hl)

end NonLocalLib.Application.E3.Lower
