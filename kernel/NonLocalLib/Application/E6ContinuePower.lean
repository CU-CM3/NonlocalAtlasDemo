module

public import NonLocalLib.Application.E6ContinueWork
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · A signed power inequality

The energy action dominates the square of the increment of the signed
power with exponent (m+1)/2. Only a finite constant is used here.
Negative and opposite signs are included.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

variable {m : ℝ}

/-- The signed power in Lemma 8.1. -/
def midpoint (m : ℝ) := (m+1)/2

def constant (m : ℝ) := 2 + (midpoint m)^2 + (midpoint m⁻¹)^2

theorem midpoint_pos (hm : 0 < m) : 0 < midpoint m := by unfold midpoint; positivity
theorem constant_pos (m : ℝ) : 0 < constant m := by unfold constant; positivity

theorem large {x y : ℝ} (hm : 1 < m) (hy : 0 ≤ y) (hxy : y ≤ x) :
    (x^(midpoint m) - y^(midpoint m))^2 ≤
      (midpoint m)^2 * ((x-y)*(x^m-y^m)) := by
  have hx := hy.trans hxy
  have hp : 1 < midpoint m := by unfold midpoint; linarith
  have h₁ := PowerTest.cutoff hp hy hxy
  have h₂ : x^(m-1)*(x-y) ≤ x^m-y^m := by
    rw [mul_sub,PowerTest.split_power hm hx,PowerTest.split_power hm hy]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (rpow_le_rpow hy hxy (sub_nonneg.mpr hm.le)) hy) _
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (rpow_le_rpow hy hxy (midpoint_pos (zero_lt_one.trans hm)).le)) h₁ 2).trans ?_
  rw [mul_pow,mul_pow,← rpow_mul_natCast hx,Nat.cast_ofNat]
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hxy))
    (sq_nonneg (midpoint m))
  refine le_trans (le_of_eq ?_) h₃
  rw [show (midpoint m-1)*(2:ℝ)=m-1 by unfold midpoint; ring]
  ring

theorem same_sign {x y : ℝ} (hm : 0 < m) (hy : 0 ≤ y) (hxy : y ≤ x) :
    (x^(midpoint m) - y^(midpoint m))^2 ≤ constant m * ((x-y)*(x^m-y^m)) := by
  have hx := hy.trans hxy
  have h₀ := mul_nonneg (sub_nonneg.mpr hxy)
    (sub_nonneg.mpr (rpow_le_rpow hy hxy hm.le))
  rcases lt_trichotomy 1 m with h|h|h
  · apply (large h hy hxy).trans
    exact mul_le_mul_of_nonneg_right (by unfold constant; nlinarith [sq_nonneg (midpoint m⁻¹)]) h₀
  · subst m
    have ha : midpoint 1 = 1 := by unfold midpoint; norm_num
    rw [ha,rpow_one,rpow_one,sq]
    exact le_mul_of_one_le_left (mul_self_nonneg _) (by unfold constant; nlinarith [sq_nonneg (midpoint 1),sq_nonneg (midpoint (1:ℝ)⁻¹)])
  have hi := (one_lt_inv₀ hm).mpr h
  have hv := large hi (rpow_nonneg hy m) (rpow_le_rpow hy hxy hm.le)
  have he : m*midpoint m⁻¹ = midpoint m := by
    unfold midpoint
    field_simp
    ring
  rw [← rpow_mul hx,← rpow_mul hy,he,rpow_rpow_inv hx hm.ne',rpow_rpow_inv hy hm.ne',
    mul_comm (x^m-y^m)] at hv
  refine hv.trans (mul_le_mul_of_nonneg_right ?_ h₀)
  unfold constant
  nlinarith only [sq_nonneg (midpoint m)]

theorem cross {x y : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x^(midpoint m)+y^(midpoint m))^2 ≤ constant m * ((x+y)*(x^m+y^m)) := by
  have e {v : ℝ} (hv : 0 ≤ v) : (v^(midpoint m))^2 = v*v^m := by
    rw [← rpow_mul_natCast hv,Nat.cast_ofNat,show midpoint m*(2:ℝ) = m+1 by unfold midpoint; ring,
      rpow_add_of_nonneg hv hm.le zero_le_one,rpow_one,mul_comm]
  have h : constant m ≥ 2 := by unfold constant; nlinarith [sq_nonneg (midpoint m),sq_nonneg (midpoint m⁻¹)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  nlinarith only [e hx,e hy,sq_nonneg (x^(midpoint m)-y^(midpoint m)),
    mul_nonneg hx (rpow_nonneg hy m),mul_nonneg hy (rpow_nonneg hx m)]

theorem gap_order {x y : ℝ} (hm : 0 < m) (hxy : y ≤ x) :
    (pressure (midpoint m) x - pressure (midpoint m) y)^2 ≤
      constant m * action m x y := by
  have hp := midpoint_pos hm
  unfold action
  rcases le_total 0 y with h|h
  · rw [E6Dissipation.pos_pressure hp (h.trans hxy),E6Dissipation.pos_pressure hp h,
      E6Dissipation.pos_pressure hm (h.trans hxy),E6Dissipation.pos_pressure hm h]
    exact same_sign hm h hxy
  rcases le_total 0 x with h'|h'
  · rw [E6Dissipation.pos_pressure hp h',E6Dissipation.neg_pressure hp h,
      E6Dissipation.pos_pressure hm h',E6Dissipation.neg_pressure hm h,
      sub_neg_eq_add,sub_neg_eq_add,sub_eq_add_neg x y]
    exact cross hm h' (neg_nonneg.mpr h)
  rw [E6Dissipation.neg_pressure hp h',E6Dissipation.neg_pressure hp h,
    E6Dissipation.neg_pressure hm h',E6Dissipation.neg_pressure hm h,
    neg_sub_neg,neg_sub_neg]
  simpa only [neg_sub_neg] using same_sign hm (neg_nonneg.mpr h') (neg_le_neg hxy)

theorem gap (hm : 0 < m) (x y : ℝ) :
    (pressure (midpoint m) x - pressure (midpoint m) y)^2 ≤ constant m * action m x y := by
  rcases le_total y x with h|h
  · exact gap_order hm h
  have H := gap_order hm h
  rw [← neg_sub,neg_sq]
  simp only [action] at H ⊢
  convert H using 1
  ring

#print axioms gap

end NonLocalLib.Application.E6Continue
