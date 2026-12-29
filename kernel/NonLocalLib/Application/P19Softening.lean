module
public import NonLocalLib.Application.P19CalibratedProfile
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Softening and a uniform derivative bound for the calibrated force
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Calibration
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P18P19.BondFlow
variable {a b s t : ℝ} {d k : ℕ}

def tangent (a b r : ℝ) :=
  2*a * (Real.exp (-(a/b*r^2)) * (1-2*(a/b*r^2)))

theorem force_derivative (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    HasDerivAt (profile ha hb).d (tangent a b r) r := by
  have h := (((((hasDerivAt_id' r).pow 2).const_mul (a/b)).neg.exp).const_mul a).mul
    ((hasDerivAt_id' r).const_mul 2)
  convert h using 1
  · rfl
  simp only [tangent,Pi.neg_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
  ring

theorem tangent_bound (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    |tangent a b r| ≤ 6*a := by
  let t := a/b*r^2
  have ht : 0 ≤ t := by unfold t; positivity
  have h₁ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h₂ : Real.exp (-t) * t ≤ 1 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    linarith [Real.add_one_le_exp t]
  have he := Real.exp_pos (-t)
  have h₃ : |Real.exp (-t) * (1-2*t)| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith [mul_nonneg he.le ht]
  rw [tangent,abs_mul,abs_of_pos (show 0 < 2*a by positivity)]
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*a)).trans_eq (by ring)

theorem force_lipschitz (ha : 0 < a) (hb : 0 < b) :
    LipschitzWith ⟨6*a,by positivity⟩ (profile ha hb).d := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun r => (force_derivative ha hb r).differentiableAt)
  intro r
  rw [(force_derivative ha hb r).deriv]
  change ‖tangent a b r‖ ≤ 6*a
  rw [Real.norm_eq_abs]
  exact tangent_bound ha hb r

theorem softening (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    (0 < tangent a b r ↔ r^2 < b / (2*a)) ∧
    (tangent a b r = 0 ↔ r^2 = b / (2*a)) ∧
    (tangent a b r < 0 ↔ b / (2*a) < r^2) := by
  have ht : 0 < 2*a := by positivity
  have he := Real.exp_pos (-(a/b*r^2))
  have hf : b * tangent a b r = 2*a * Real.exp (-(a/b*r^2)) * (b - r^2*(2*a)) := by
    unfold tangent
    field_simp
  have hp := mul_pos ht he
  rw [lt_div_iff₀ ht,eq_div_iff ht.ne',div_lt_iff₀ ht]
  constructor
  · rw [← mul_pos_iff_of_pos_left hb,hf,mul_pos_iff_of_pos_left hp,sub_pos]
  constructor
  · rw [← mul_eq_zero_iff_left hb.ne',hf,mul_eq_zero_iff_left hp.ne',sub_eq_zero,eq_comm]
  · have neg (x y : ℝ) (h : 0 < x) : x*y < 0 ↔ y < 0 := by
      rw [← neg_pos,← mul_neg,mul_pos_iff_of_pos_left h,neg_pos]
    rw [← neg _ _ hb,hf,neg _ _ hp,sub_neg]

#print axioms force_derivative
#print axioms tangent_bound
#print axioms force_lipschitz
#print axioms softening

end NonLocalLib.Application.P19.Calibration
