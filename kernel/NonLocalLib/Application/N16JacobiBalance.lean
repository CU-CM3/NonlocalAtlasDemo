module

public import NonLocalLib.Application.N16JacobiRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact cancellation of the divergent constant terms
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}

theorem shift_power (hl : s < 1) (c : ℝ) :
    Tendsto (fun x => shift c x^s - shift (-c) x^s) atTop (𝓝 0) := by
  have h (b : ℝ) := power_drift hl (shift_atTop b)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ hx => shift_dist b hx)
  simpa only [sub_sub_sub_cancel_right,sub_zero] using (h c).sub (h (-c))

theorem balance (hs : 0 < s) (ht : 0 < t) (c : ℝ) (hx : 0 < x) :
    response s s t (t*c) (shift c x)⁻¹ + response s s t (t*(-c)) (shift (-c) x)⁻¹ =
      2*response s s t 0 x⁻¹ + t^s/(2*s)*(shift c x^s-shift (-c) x^s)^2 := by
  have h := twin_eq hs ht c hx
  unfold twin part at h
  have h₁ := shift_pos c hx
  have h₂ := shift_pos (-c) hx
  rw [← scale_sq s h₁,← scale_sq s h₂,← scale_sq s hx,← shift_mul hx c,
    Real.mul_rpow h₁.le h₂.le,show (shift c x ^ 2)^s = (shift c x^s)^2 by
      rw [scale_sq s h₁,← Real.rpow_mul_natCast h₁.le];push_cast;rw [mul_comm],
    show (shift (-c) x ^ 2)^s = (shift (-c) x^s)^2 by
      rw [scale_sq s h₂,← Real.rpow_mul_natCast h₂.le];push_cast;rw [mul_comm]] at h
  linear_combination -h

theorem chord_limit (hs : 0 < s) (hl : s < 1) (ht : 0 < t) (b : ℝ)
    (ha : Tendsto (fun x => 2*response s s t 0 x⁻¹) atTop (𝓝 a)) :
    Tendsto (fun x => response s s t b x⁻¹ + response s s t (-b) x⁻¹) atTop (𝓝 a) := by
  let c := b/t
  have h₁ : t*c = b := mul_div_cancel₀ _ ht.ne'
  have h₂ : t*(-c) = -b := by rw [mul_neg,h₁]
  have H := ((ha.add (((shift_power hl c).pow 2).const_mul (t^s/(2*s)))).sub
    (resp_drift hs hl ht b c)).sub (resp_drift hs hl ht (-b) (-c))
  simp only [zero_pow (by norm_num : 2 ≠ (0:ℕ)),mul_zero,add_zero,sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have he := balance hs ht c hx
  rw [h₁,h₂] at he
  linarith only [he]

end NonLocalLib.Application.N16.Jacobi
