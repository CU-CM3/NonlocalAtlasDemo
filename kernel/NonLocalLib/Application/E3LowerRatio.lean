module

public import NonLocalLib.Application.E3LowerLow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Two one-sided power estimates for the weighted tests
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


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

theorem power_gap (hp : 1 < p) (hx : 0 < x) (hy : 0 ≤ y) :
    x^p - y^p ≤ p*x^(p-1)*(x-y) := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y/x-1 by linarith [show 0 ≤ y/x by positivity]) hp.le
  have e : x^(p-1) = x^p / x := by rw [rpow_sub hx, rpow_one]
  rw [e, ← div_le_div_iff_of_pos_right (rpow_pos_of_pos hx p)]
  rw [show 1 + (y/x-1) = y/x by ring, div_rpow hy hx.le] at h
  convert sub_le_sub_left h 1 using 1 <;> field_simp
  ring

theorem inverse_gap (hb : 0 < β) (hb' : β ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    β*(x-y)*y^(-β) ≤ x*(y^(-β)-x^(-β)) := by
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ y/x-1 by linarith [show 0 ≤ y/x by positivity]) hb.le hb'
  rw [show 1 + (y/x-1) = y/x by ring, div_rpow hy.le hx.le] at h
  rw [rpow_neg hy.le, rpow_neg hx.le]
  have a := mul_le_mul_of_nonneg_left h (show 0 ≤ x / y^β by positivity)
  field_simp at a ⊢
  linarith

/-- The first test obtains a higher moment. The second recovers the local data mass. -/
def Dual (β c d : ℝ) : Prop := (c = 0 ∧ d = 0) ∨ (c = 1 ∧ d = β)

theorem Dual.range (h : Dual β c d) (hb : 0 < β) : 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by norm_num, by norm_num, by positivity⟩

theorem Dual.control (h : Dual β c d) (hb : 0 < β) (hy : 1 ≤ y) (hxy : y ≤ x) :
    c+y^(-β) ≤ 2*y^(-β)*x^d := by
  have h₀ : 0 < y := zero_lt_one.trans_le hy
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [rpow_zero, mul_one, zero_add]
    linarith [rpow_pos_of_pos h₀ (-β)]
  · have e := rpow_le_rpow h₀.le hxy hb.le
    have g := one_le_rpow hy hb.le
    rw [rpow_neg h₀.le]
    field_simp
    linarith

theorem dual_small (hb : 0 < β) (hy : 1 ≤ y) (hc : c ≤ 1) :
    c+y^(-β) ≤ 2 := by
  linarith [rpow_le_one_of_one_le_of_nonpos hy (neg_nonpos.mpr hb.le)]

theorem dual_order (hb : 0 < β) (hc : 0 ≤ c) (hy : 0 < y) (hxy : y ≤ x)
    (hp : 1 < p) (ha : 0 ≤ a) (_hb₀ : 0 ≤ b)
    (h : (c+y^(-β))*b^p < (c+x^(-β))*a^p) : b < a := by
  by_contra! he
  exact h.not_ge (mul_le_mul (add_le_add_right
    (rpow_le_rpow_of_nonpos hy hxy (neg_nonpos.mpr hb.le)) _)
      (rpow_le_rpow ha he (by linarith)) (by positivity) (by positivity))

theorem dual_grad (hb : 0 < β) (hb' : β ≤ 1) (hd : Dual β c d) (hy : 1 ≤ y)
    (hxy : y ≤ x) (hp : 1 < p) (ha : 0 < a) (hb₀ : 0 ≤ b)
    (h : (c+y^(-β))*b^p < (c+x^(-β))*a^p) :
    (x-y)*a ≤ (2*p/β)*x^(1+d)*(a-b) := by
  have hy₀ : 0 < y := by linarith
  have hx : 0 < x := hy₀.trans_le hxy
  have hc := (hd.range hb).1
  have hl := dual_order hb hc hy₀ hxy hp ha.le hb₀ h
  have h₀ : 0 < p := by linarith
  have ht : 0 < β*y^(-β)*a^(p-1) := by positivity
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = β*(x-y)*y^(-β)*a^p := by
      rw [show a^(p-1) = a^p/a by rw [rpow_sub ha,rpow_one]]
      field_simp
    _ ≤ x*(y^(-β)-x^(-β))*a^p :=
      mul_le_mul_of_nonneg_right (inverse_gap hb hb' hx hy₀) (by positivity)
    _ ≤ x*((c+y^(-β))*(a^p-b^p)) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hx.le
      linarith
    _ ≤ x*((2*y^(-β)*x^d)*(p*a^(p-1)*(a-b))) := by
      apply mul_le_mul_of_nonneg_left _ hx.le
      exact mul_le_mul (hd.control hb hy hxy) (power_gap hp ha hb₀)
        (sub_nonneg.mpr (rpow_le_rpow hb₀ hl.le h₀.le)) (by positivity)
    _ = _ := by rw [rpow_add hx, rpow_one]; field_simp

end NonLocalLib.Application.E3.Lower
