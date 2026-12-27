module

public import NonLocalLib.Application.E3MeasureIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Absorbing both exceptional ranges into the left side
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

theorem absorb_terms (hq : 1 ≤ q) (hV : 0 < V) (hA : 0 < A) (hM : 0 < M) (hZ : 0 < Z)
    (h : V*A^q ≤ V*(A/4)^q + V*(M*A)^q/(64*M)^q + F/Z) :
    V*A^q*Z ≤ 2*F := by
  have hc (d : ℝ) (hd : 4 ≤ d) : V*(A/d)^q ≤ V*A^q/4 := by
    have hd' : 0 < d := by linarith
    have hh : 4 ≤ d^q := by
      refine hd.trans ?_
      simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ d by linarith) hq
    rw [div_rpow hA.le hd'.le,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hh
  have he : V*(M*A)^q/(64*M)^q = V*(A/64)^q := by
    rw [mul_rpow hM.le hA.le,mul_rpow (by norm_num) hM.le,div_rpow hA.le (by norm_num)]
    field_simp
  rw [he] at h
  have h₀ : V*A^q/2 ≤ F/Z := by linarith only [h,hc 4 le_rfl,hc 64 (by norm_num)]
  linarith only [(le_div_iff₀ hZ).mp h₀]

theorem combine_powers (hR : 0 < R) (hA : 0 < A) (V N p σ C : ℝ) :
    V*R^N*A^(expo p)*(C*R^(-σ)*A^(p-1-expo p)) = (V*C*R^(N-σ))*A^(p-1) := by
  rw [rpow_sub hA (p-1),rpow_neg hR.le,rpow_sub hR]
  field_simp

end NonLocalLib.Application.E3.MeasureData
