module

public import NonLocalLib.Application.E3MeasureDescent
public import NonLocalLib.Application.E3MeasureExtent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A telescoping lemma for all small positive radii
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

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


variable {e bgt mns : ℝ → ℝ} {g₀ : ℕ → ℝ}
structure Iteration (l R : ℝ) (e bgt : ℝ → ℝ) : Prop where
  initial : 0 < R
  ratio : 0 < l
  small : l < 1
  nonneg : ∀ r, 0 < r → 0 ≤ e r
  positive : ∀ r, 0 < r → 0 ≤ bgt r
  step : ∀ r, 0 < r → r ≤ R → e r + bgt (l*r) ≤ bgt r

def rad (l R : ℝ) (i : ℕ) := l^i*R

theorem rad_zero (l R : ℝ) : rad l R 0 = R := by
  simp [rad]

theorem rad_next (l R : ℝ) (n : ℕ) : rad l R (n+1) = l*rad l R n := by
  simp only [rad,pow_succ];ring

theorem Iteration.pos (h : Iteration l R e bgt) (i : ℕ) : 0 < rad l R i :=
  mul_pos (pow_pos h.ratio _) h.initial

theorem Iteration.le (h : Iteration l R e bgt) (i : ℕ) : rad l R i ≤ R :=
  mul_le_of_le_one_left h.initial.le (pow_le_one₀ h.ratio.le h.small.le)

theorem Iteration.down (h : Iteration l R e bgt) :
    Tendsto (rad l R) atTop (𝓝 0) := by
  simpa only [zero_mul] using!
    (tendsto_pow_atTop_nhds_zero_of_lt_one h.ratio.le h.small).mul_const R

theorem Iteration.telescope (h : Iteration l R e bgt) (i : ℕ) :
    e (rad l R i)+bgt (rad l R (i+1)) ≤ bgt (rad l R i) := by
  rw [rad_next]
  exact h.step _ (h.pos i) (h.le i)

theorem Iteration.dec (h : Iteration l R e bgt) : Antitone (fun n => bgt (rad l R n)) :=
  antitone_nat_of_succ_le (fun i => (le_add_of_nonneg_left
    (h.nonneg _ (h.pos i))).trans (h.telescope i))

end NonLocalLib.Application.E3.MeasureData
