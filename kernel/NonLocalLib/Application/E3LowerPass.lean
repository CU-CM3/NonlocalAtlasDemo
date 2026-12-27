module

public import NonLocalLib.Application.E3LowerWeak
public import NonLocalLib.Application.E3LowerFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A discrete potential estimate for the limiting measure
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

variable {a₀ : Approximation μ ν Ω p σ L u}

theorem Factors.eventually (h : Factors μ p σ L) (ha : Positive a₀) (hΩ : IsOpen Ω)
    (hi : ball o R ⊆ Ω) (hR : 0 < R) (hH : 0 < H)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y)
    (ht : tailSize μ p σ (minus u) o (R/2) ≤ H)
    (ht₀ : 0 < t) (ht' : t ≤ rad h.l (R/2) i) :
    ∀ᶠ j in atTop, stack (quota μ p σ (scaledData L (a₀.fj j)) o) h.l (R/2) i ≤
      h.left * ballMean μ (a₀.uj j) o t + h.right * H := by
  have ho := h.fee.orders
  filter_upwards [ha.start ho hΩ h.pos h.high hi hR hH hn ht h.mult h.initial] with j hj
  have h₀ : Integrable (scaledData L (a₀.fj j)) μ :=
    (a₀.density j).const_mul (L*L)
  have h₁ : ∀ x, 0 ≤ scaledData L (a₀.fj j) x :=
    fun x => mul_nonneg (mul_self_nonneg _) (ha.nn j x)
  have h₂ := h.fee.bound (half_pos hR) (ha.equation ho hΩ j) h₀ h₁
    ((ball_subset_ball (by linarith : R/2 ≤ R)).trans hi) hj.1 ht₀ ht'
    ((ho.of_space (a₀.energy j)).finite o ht₀) hj.2
  refine h₂.trans_eq ?_
  unfold Factors.right Factors.left
  ring

theorem Factors.pass [IsFiniteMeasure ν] (h : Factors μ p σ L) (ha : Positive a₀)
    (hΩ : IsOpen Ω) (hi : ball o R ⊆ Ω) (hR : 0 < R) (hH : 0 < H)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y)
    (ht : tailSize μ p σ (minus u) o (R/2) ≤ H)
    (ht₀ : 0 < t) (ht' : t ≤ rad h.l (R/2) i) :
    stack (atom ν p σ o) h.l (R/2) i ≤ h.left * ballMean μ u o t + h.right * H := by
  have he := mean_convergence a₀ h.fee.orders o ht₀
  apply le_of_forall_pos_le_add
  intro ε he'
  apply ge_of_tendsto (((he.const_mul h.left).add_const (h.right*H)).add_const ε)
  have h₃ := h.fee.ratio.stack_liminf (half_pos hR)
    (F:=atom ν p σ o) (G:=fun j => quota μ p σ (scaledData L (a₀.fj j)) o)
    (fun _ hr hr' _ he => ha.lower h.fee.orders.exp
      ((ball_subset_ball (hr'.trans (by linarith))).trans hi) hr he) i he'
  filter_upwards [h₃,h.eventually ha hΩ hi hR hH hn ht ht₀ ht'] with j hj hj'
  exact hj.trans (add_le_add_left hj' _)

theorem Factors.discrete [IsFiniteMeasure ν] (h : Factors μ p σ L) (ha : Positive a₀)
    (hΩ : IsOpen Ω) (hi : ball o R ⊆ Ω) (hR : 0 < R)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y)
    (ht : 0 < t) (ht' : t ≤ rad h.l (R/2) i) :
    stack (atom ν p σ o) h.l (R/2) i ≤
      h.left * ballMean μ u o t + h.right * tailSize μ p σ (minus u) o (R/2) := by
  let T := tailSize μ p σ (minus u) o (R/2)
  have hT : 0 ≤ T := tail_nn _ _ _ _ _ (half_pos hR)
  apply le_of_forall_pos_le_add
  intro ε he
  have he' := div_pos he h.right_pos
  refine (h.pass ha hΩ hi hR (add_pos_of_nonneg_of_pos hT he') hn
    (le_add_of_nonneg_right he'.le) ht ht').trans_eq ?_
  rw [mul_add,mul_div_cancel₀ _ h.right_pos.ne',add_assoc]

#print axioms Factors.discrete

end NonLocalLib.Application.E3.Lower
