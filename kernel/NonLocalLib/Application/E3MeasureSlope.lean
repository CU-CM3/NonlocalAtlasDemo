module

public import NonLocalLib.Application.E3ExcessTheorem
public import NonLocalLib.Application.E4ForceProximity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A bounded test for measure data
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

theorem negative_gap (hb : 0 < β) (hx : 1 ≤ x) (hxy : x ≤ y) :
    x^(-β)-y^(-β) ≤ β*(y-x) := by
  rcases hxy.eq_or_lt with rfl|h
  · simp
  have hx' := zero_lt_one.trans_le hx
  have hd (z : ℝ) (hz : z ∈ Icc x y) :
      HasDerivAt (fun t : ℝ => t^(-β)) ((-β)*z^(-β-1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl (hx'.trans_le hz.1).ne')
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => t^(-β)) (fun t => (-β)*t^(-β-1)) h
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have h₀ := rpow_le_one_of_one_le_of_nonpos (hx.trans hz.1.le) (show -β-1 ≤ 0 by linarith)
  have h₁ := mul_le_of_le_one_right hb.le h₀
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h.le)
  have h₃ : -β*z^(-β-1)*(y-x) = y^(-β)-x^(-β) := (eq_div_iff (sub_pos.mpr h).ne').mp he
  linarith only [h₂,h₃]

def level (b β x : ℝ) := 1 - (max (x/b) 1)^(-β)

theorem level_bounds (hb : 0 < β) (b x : ℝ) :
    0 ≤ level b β x ∧ level b β x ≤ 1 :=
  ⟨sub_nonneg.mpr (rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (neg_nonpos.mpr hb.le)),
    sub_le_self _ (rpow_nonneg (zero_le_one.trans (le_max_right _ _)) _)⟩

theorem level_pair (hb : 0 < b) (hβ : 0 < β) (hxy : x ≤ y) :
    level b β x ≤ level b β y ∧ level b β y-level b β x ≤ β/b*(y-x) := by
  have h : max (x/b) 1 ≤ max (y/b) 1 := max_le_max (div_le_div_of_nonneg_right hxy hb.le) le_rfl
  have hp := zero_lt_one.trans_le (le_max_right (x/b) (1:ℝ))
  refine ⟨sub_le_sub_left (rpow_le_rpow_of_nonpos hp h (by linarith)) _,?_⟩
  rw [level,level,sub_sub_sub_cancel_left]
  have hh := abs_max_sub_max_le_abs (y/b) (x/b) 1
  rw [abs_of_nonneg (sub_nonneg.mpr h),← sub_div,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxy) hb.le)] at hh
  exact (negative_gap hβ (le_max_right _ _) h).trans
    ((mul_le_mul_of_nonneg_left hh hβ.le).trans_eq (by ring))

end NonLocalLib.Application.E3.MeasureData
