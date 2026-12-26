module

public import NonLocalLib.Application.H9ContinueFormula
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Consistency in Lemma B.1 for the actual BDF polynomial

For x = τz set D(x) = δ(exp(−x)). The finite geometric series
gives the exact identity D'(x)−1 = −(1−exp(−x))^k. This yields
the full order k bound on a closed ball, without a branch choice
for the logarithm and without a Taylor estimate as a premise.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

def discrete (k : ℕ) (z : ℂ) := bdf k (exp (-z))

def ratio (k : ℕ) := dslope (discrete k) 0

theorem discrete_zero (k : ℕ) : discrete k 0 = 0 := by
  simp [discrete,bdf_factor]

theorem discrete_deriv (k : ℕ) (z : ℂ) :
    HasDerivAt (discrete k) (1-(1-exp (-z))^k) z := by
  let e := fun x : ℂ => 1-exp (-x)
  have he : HasDerivAt e (exp (-z)) z := by
    simpa [e] using (hasDerivAt_id' z).neg.cexp.const_sub 1
  have ht (j : ℕ) (_ : j ∈ range k) :
      HasDerivAt (fun x => e x ^ (j+1) / ((j:ℂ)+1)) (e z^j * exp (-z)) z := by
    have hne : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    convert (he.fun_pow (j+1)).div_const ((j:ℂ)+1) using 1
    rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
  have hi : (∑ j ∈ range k, e z^j * exp (-z)) = 1-(1-exp (-z))^k := by
    rw [← Finset.sum_mul]
    have hg := geom_sum_mul (e z) k
    rw [show e z-1 = -exp (-z) by unfold e; ring,mul_neg] at hg
    change _ = 1-e z^k
    linear_combination -hg
  rw [← hi]
  exact HasDerivAt.fun_sum ht

theorem ratio_continuous (k : ℕ) : Continuous (ratio k) := by
  have h : Differentiable ℂ (discrete k) := fun z => (discrete_deriv k z).differentiableAt
  exact continuous_iff_continuousAt.mpr fun z => ((h.analyticAt z).dslope 0).continuousAt

theorem ratio_one (hk : 1 ≤ k) : ratio k 0 = 1 := by
  rw [ratio,dslope_same,(discrete_deriv k 0).deriv]
  simp [zero_pow (Nat.ne_of_gt hk)]

theorem ratio_eq (k : ℕ) (z : ℂ) : z * ratio k z = discrete k z := by
  simpa only [ratio,sub_zero,discrete_zero,smul_eq_mul] using sub_smul_dslope (discrete k) 0 z

theorem exponential_variation (hz : ‖z‖ ≤ R) : ‖1-exp (-z)‖ ≤ Real.exp R * ‖z‖ := by
  have hb := convex_closedBall (0:ℂ) R
  have he : ∀ y ∈ Metric.closedBall (0:ℂ) R, ‖exp y‖ ≤ Real.exp R := by
    intro y hy
    rw [norm_exp,Real.exp_le_exp]
    exact (re_le_norm y).trans (by simpa using hy)
  rw [norm_sub_rev]
  simpa using hb.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hasDerivAt_exp y).hasDerivWithinAt) he
    (x := 0) (by simpa using (norm_nonneg z).trans hz)
    (y := -z) (by simpa using hz)

theorem discrete_order (k : ℕ) (hz : ‖z‖ ≤ R) :
    ‖discrete k z-z‖ ≤ (Real.exp R)^k * ‖z‖^(k+1) := by
  have hd (y : ℂ) : HasDerivAt (fun x => discrete k x-x) (-(1-exp (-y))^k) y := by
    simpa using (discrete_deriv k y).fun_sub (hasDerivAt_id' y)
  have he (y : ℂ) (hy : y ∈ Metric.closedBall (0:ℂ) ‖z‖) :
      ‖-(1-exp (-y))^k‖ ≤ (Real.exp R * ‖z‖)^k := by
    have hy' : ‖y‖ ≤ ‖z‖ := by simpa using hy
    rw [norm_neg,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((exponential_variation (hy'.trans hz)).trans
      (mul_le_mul_of_nonneg_left hy' (Real.exp_pos _).le)) _
  have hh := (convex_closedBall (0:ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hd y).hasDerivWithinAt) he
    (x := 0) (by simp) (y := z) (by simp)
  simpa [discrete_zero,mul_pow,pow_succ,mul_assoc] using hh

theorem ratio_order (hk : 1 ≤ k) (hz : ‖z‖ ≤ R) :
    ‖ratio k z - 1‖ ≤ (Real.exp R)^k * ‖z‖^k := by
  rcases eq_or_ne z 0 with rfl|hn
  · rw [ratio_one hk,sub_self,norm_zero]
    positivity
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hn)).mp
  rw [← norm_mul,mul_sub,ratio_eq,mul_one]
  refine (discrete_order k hz).trans_eq ?_
  rw [pow_succ]
  ring

#print axioms discrete_order

end NonLocalLib.Application.H9Continue
