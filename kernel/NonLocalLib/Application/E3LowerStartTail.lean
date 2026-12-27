module

public import NonLocalLib.Application.E3LowerNegative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Uniform initial control of the negative tails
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

theorem start_tail_eventually (a₀ : Approximation μ ν Ω p σ L u)
    (ho : Orders μ p σ) (hR : 0 < R) (hH : 0 < H)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y)
    (ht : tailSize μ p σ (minus u) o (R/2) ≤ H) (hC : 1 ≤ C)
    (hC' : 2^(p-1)*(2^σ+1) ≤ C^(p-1)) :
    ∀ᶠ j in atTop, R^σ * outside μ p σ (minus (a₀.uj j)) o (R/4) ≤ (C*H)^(p-1) := by
  have hr : 0 < R/4 := by positivity
  have hr' := half_pos hR
  have hp := ho.exp
  have hp' := sub_pos.mpr hp
  have h₀ := rpow_le_rpow (tail_nn _ _ _ _ _ hr') ht hp'.le
  rw [tail_power hp hr'] at h₀
  have h₁ : R^σ * outside μ p σ (minus u) o (R/4) ≤ 2^σ*H^(p-1) := by
    rw [negative_fixed hp (by linarith : R/4 ≤ R/2)
      (ae_mono (Measure.restrict_mono (ball_subset_ball (by linarith : R/2 ≤ R)) le_rfl) hn)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (2:ℝ)^σ))
    rw [← mul_assoc,← mul_rpow two_pos.le hr'.le,show 2*(R/2)=R by ring]
  have he := (a₀.small_outer ho o hr).const_mul (R^σ)
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (rpow_pos_of_pos hH (p-1)))] with j hj
  have h₂ := a₀.profile ho
  have h₃ := (ho.of_space (a₀.energy j)).sub h₂ hp
  have h₄ := negative_compare hp hr o (negative_remote hp h₂.measurable h₂.remote) h₃.remote
  rw [mul_rpow (zero_le_one.trans hC) hH.le]
  refine (mul_le_mul_of_nonneg_left h₄ (rpow_nonneg hR.le σ)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hC' (by positivity)))
  rw [mul_left_comm,mul_add,mul_assoc _ (2^σ+1),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ (le_of_lt hj)) (by positivity)

end NonLocalLib.Application.E3.Lower
