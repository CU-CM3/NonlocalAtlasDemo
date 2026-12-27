module

public import NonLocalLib.Application.E4ForceCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Uniform scaling of source terms on small levels
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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
theorem coefficient (hV : 0 < V) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    V^(1-b) ≤ V+1 := by
  rcases le_total V 1 with h|h
  · exact (rpow_le_one hV.le h (sub_nonneg.mpr hb')).trans (le_add_of_nonneg_left hV.le)
  have hh := rpow_le_rpow_of_exponent_le h (sub_le_self (1:ℝ) hb)
  rw [rpow_one] at hh
  exact hh.trans (le_add_of_nonneg_right zero_le_one)

theorem source_rate (hV : 0 < V) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hf : 0 ≤ F) (hA : 0 < A) (hm : 0 ≤ m) (hr : 0 < r) (hR : r ≤ R)
    (hc : m ≤ V*r^N)
    (hd : δ*(p-1) ≤ σ-N*b)
    (he : F*R^(σ-N*b-δ*(p-1)) ≤ A^(p-1)) :
    r^σ*(F*m^(1-b)) ≤ (V+1)*r^N*(A*r^δ)^(p-1) := by
  have h₀ := (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hr.le hR (sub_nonneg.mpr hd)) hf).trans he
  have h₁ := rpow_le_rpow hm hc (sub_nonneg.mpr hb')
  rw [mul_rpow hV.le (by positivity),← rpow_mul hr.le] at h₁
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hf)
    (rpow_nonneg hr.le σ)).trans ?_
  have h₂ := mul_le_mul (coefficient hV hb hb') h₀ (by positivity) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ r^(N+δ*(p-1)) by positivity)
  rw [mul_rpow hA.le (by positivity),← rpow_mul hr.le]
  refine le_trans (le_of_eq ?_) (h₃.trans_eq ?_)
  · rw [show σ-N*b-δ*(p-1) = σ+N*(1-b)-(N+δ*(p-1)) by ring,
      rpow_sub hr,rpow_add hr]
    field_simp
  rw [rpow_add hr];ring

def steep (p : ℝ) := (2:ℝ)^(p-1)*2^(p-1)

theorem steep_pos (p : ℝ) : 0 < steep p := by unfold steep; positivity

end NonLocalLib.Application.E4.Force
