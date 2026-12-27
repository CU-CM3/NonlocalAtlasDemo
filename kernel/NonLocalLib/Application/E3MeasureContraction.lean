module

public import NonLocalLib.Application.E3MeasureStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Choose contraction before fixing the comparison tolerance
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

theorem small_ratio (hα : 0 < α) (A : ℝ) (hε : 0 < ε) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1/4 ∧ A*(2*l)^α ≤ ε/2 := by
  have h : Continuous (fun z : ℝ => A*(2*z)^α) := by fun_prop (disch := positivity)
  have ht : Tendsto (fun z : ℝ => A*(2*z)^α) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,Real.zero_rpow hα.ne'] using h.continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have h₁ : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  have h₂ : ∀ᶠ z in 𝓝[>] (0:ℝ), z ≤ 1/4 :=
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1/4)).filter_mono nhdsWithin_le_nhds
  exact (h₁.and (h₂.and (ht.eventually (eventually_le_nhds (half_pos hε))))).exists

theorem combine (hC : 0 < C) (hW : 0 < W)
    (hl : 0 < l) (hA : 0 ≤ A) (hX : 0 ≤ X)
    (h : C*W*k*C*(2*l)^α ≤ ε/2)
    (hu : Y ≤ C*(V+K*A)) (hv : V ≤ W*(2*l)^α*Z) (hz : Z ≤ k*(C*(X+A))) :
    Y ≤ ε/2*X + (ε/2+C*K)*A := by
  have h₀ := hv.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have h₁ := hu.trans (mul_le_mul_of_nonneg_left (add_le_add_left h₀ _) hC.le)
  linarith only [h₁,mul_le_mul_of_nonneg_right h (add_nonneg hX hA)]

theorem insert_cost (hε : 0 < ε) (hD : 0 < D)
    (h : Y ≤ ε/2*X + D*A) (ha : A ≤ X/(2*D/ε)+K*F) :
    Y ≤ ε*X+D*K*F := by
  have he : D*(X/(2*D/ε)) = ε/2*X := by field_simp
  have h₀ := mul_le_mul_of_nonneg_left ha hD.le
  rw [mul_add,he] at h₀
  linarith only [h,h₀]

end NonLocalLib.Application.E3.MeasureData
