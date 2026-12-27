module

public import NonLocalLib.Application.E3LowerNegative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Negative local moments disappear under approximation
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

theorem start_moment_eventually (a₀ : Approximation μ ν Ω p σ L u)
    (ho : Orders μ p σ) (hR : 0 < R) (hH : 0 < H)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y) :
    ∀ᶠ j in atTop, (∫ y in ball o R, minus (a₀.uj j) y ^ (p-1) ∂μ) ≤
      R^(dim E)*H^(p-1) := by
  have hp := ho.exp
  have hq := (expo_ge p).trans a₀.order
  have he := a₀.strong.lower_limit (sub_pos.mpr hp) hq (fun j =>
    (a₀.energy j).measurable) o hR
  filter_upwards [he.eventually (gt_mem_nhds (by positivity :
    0 < R^(dim E)*H^(p-1)))] with j hj
  have h₀ := (ho.of_space (a₀.energy j)).sub (a₀.profile ho) hp
  let _ := finite_ball μ o R
  have h₁ := (smaller_moment h₀.measurable (sub_pos.mpr hp) (expo_ge p) one_pos
    (h₀.localQ o _ hR)).1
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y =>
    rpow_nonneg (show 0 ≤ minus (a₀.uj j) y from nonneg _) _) h₁ ?_).trans (le_of_lt hj)
  filter_upwards [hn] with y hy
  refine rpow_le_rpow (nonneg _) (max_le ?_ (abs_nonneg _)) (sub_nonneg.mpr hp.le)
  rw [Pi.sub_apply]
  linarith [neg_le_abs (a₀.uj j y-u y)]

end NonLocalLib.Application.E3.Lower
