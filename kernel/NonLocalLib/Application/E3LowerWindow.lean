module

public import NonLocalLib.Application.E3LowerPass
public import NonLocalLib.Application.E3LowerShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Truncated lower bound valid at every sufficiently small radius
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

open E4.Bound hiding rad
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

def Factors.constant (h : Factors μ p σ L) :=
  thickness (dim E) p σ h.l * (h.left + h.right)

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem Factors.constant_pos (h : Factors μ p σ L) : 0 < h.constant :=
  mul_pos (thick_pos _ _ _ h.fee.ratio.1) (add_pos h.left_pos h.right_pos)

variable {a₀ : Approximation μ ν Ω p σ L u}

theorem Factors.truncated [IsFiniteMeasure ν] (h : Factors μ p σ L)
    (ha : Positive a₀) (hσ : σ < dim E)
    (hΩ : IsOpen Ω) (hi : ball o R ⊆ Ω) (hR : 0 < R)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y) (i : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∫ x in Ioc (rad h.l (R/2) i/4) (R/2/4), ‖MeasureData.density ν p σ o x‖) ≤
        h.constant*(ballMean μ u o t + tailSize μ p σ (minus u) o (R/2)) := by
  have ho := h.fee.orders
  have hl := h.fee.ratio
  have h₀ := hl.shells ho.exp hσ (half_pos hR) ν o i
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (hl.pos (half_pos hR) i))] with t ht ht'
  have ht₀ : 0 < t := ht
  have ht₁ := le_of_lt (show t < rad h.l (R/2) i from ht')
  have h₁ := h.discrete ha hΩ hi hR hn ht₀ ht₁
  have ht₂ := ht₁.trans ((hl.le (half_pos hR) i).trans (show R/2 ≤ R by linarith))
  have h₂ := floor_mean ht₀ ht₂ ((a₀.profile ho).finite o ht₀) hn
  have h₃ := tail_nn μ p σ (minus u) o (half_pos hR)
  refine h₀.2.trans ?_
  rw [Factors.constant,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (thick_pos _ _ _ hl.1).le
  refine h₁.trans ?_
  linarith only [mul_nonneg h.left_pos.le h₃,mul_nonneg h.right_pos.le h₂]

end NonLocalLib.Application.E3.Lower
