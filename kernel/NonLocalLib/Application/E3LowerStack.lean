module

public import NonLocalLib.Application.E3LowerAdvance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Accumulated masses on concentric balls
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound hiding rad

variable {θ α T₀ M₀ : ℝ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff TestSplit E1.Osc

open NonLocalLib.Kernel.ImplicitFlow
variable {x y v w u a₀ a₁ b₀ b₁ z₀ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {g : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

def stack (F : ℝ → ℝ) (l R : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => stack F l R i + F (rad l R i)

theorem SmallRatio.lt (h : SmallRatio p σ l) : l < 1 := h.2.1.trans_lt (by norm_num)

theorem SmallRatio.pos (h : SmallRatio p σ l) (hR : 0 < R) (i : ℕ) :
    0 < rad l R i := mul_pos (pow_pos h.1 _) hR

theorem SmallRatio.le (h : SmallRatio p σ l) (hR : 0 < R) (i : ℕ) :
    rad l R i ≤ R := mul_le_of_le_one_left hR.le (pow_le_one₀ h.1.le h.lt.le)

theorem SmallRatio.down (h : SmallRatio p σ l) (R : ℝ) :
    Tendsto (rad l R) atTop (𝓝 0) := by
  simpa only [zero_mul] using!
    (tendsto_pow_atTop_nhds_zero_of_lt_one h.1.le h.lt).mul_const R

theorem SmallRatio.stack_liminf (h : SmallRatio p σ l) (hR : 0 < R)
    {F : ℝ → ℝ} {G : ℕ → ℝ → ℝ}
    (hF : ∀ r, 0 < r → r ≤ R → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ j in atTop, F r ≤ G j r + δ) (i : ℕ) (he : 0 < ε) :
    ∀ᶠ j in atTop, stack F l R i ≤ stack (G j) l R i + ε := by
  induction i generalizing ε with
  | zero => simp [stack,he.le]
  | succ i ih =>
    filter_upwards [ih (half_pos he),hF _ (h.pos hR i) (h.le hR i) _ (half_pos he)]
      with j hj hj'
    rw [stack,stack]
    linarith

end NonLocalLib.Application.E3.Lower
