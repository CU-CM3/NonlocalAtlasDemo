module

public import NonLocalLib.Application.H7ContinueWeights
public import NonLocalLib.Application.H7ContinueInterpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · An exact cell identity for the L1 formula

The integral of the linear interpolant separates into a boundary
difference and the weighted discrete increment. The terminal cell
is handled without ever integrating the bare singular derivative
of the kernel through its pole.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open MeasureTheory Real Set NonLocalLib.Kernel.CaputoCell

variable {α t a z : ℝ} {m : ℕ}

def pole (α t s : ℝ) := (t-s)^(-(α+1))

def ramp (α t a s : ℝ) := (a+1-s) * pole α t s

def edge (α : ℝ) (u : ℝ → ℝ) (t a : ℝ) := (u t-u a) * (t-a)^(-α)

def cellMemory (α : ℝ) (u : ℝ → ℝ) (t a x : ℝ) := (u t-line u a x) * pole α t x

theorem pole_mass (ha : 0 < α) (ht : a+1 ≤ t) (hz : a+1 = t → z = 0) :
    IntervalIntegrable (fun s => z * pole α t s) volume a (a+1) ∧
    α * (∫ s in a..a+1, z * pole α t s) =
      z * ((t-(a+1))^(-α) - (t-a)^(-α)) := by
  rcases ht.eq_or_lt with he | hp
  · rw [hz he]
    simp [intervalIntegrable_const]
  have h₀ : (0:ℝ) ∉ uIcc (t-(a+1)) (t-a) := by
    rw [uIcc_of_le (by linarith : t-(a+1) ≤ t-a)]
    exact fun h => (sub_pos.mpr hp).not_ge h.1
  constructor
  · apply IntervalIntegrable.const_mul
    have hh : ContinuousOn (pole α t) (Icc a (a+1)) :=
      (continuousOn_const.sub continuousOn_id).rpow_const
        (fun _ hx => Or.inl (sub_pos.mpr (hx.2.trans_lt hp)).ne')
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : a ≤ a+1)]
    exact hh
  · unfold pole
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun r : ℝ => r^(-(α+1))) t,
      integral_rpow (Or.inr ⟨by linarith, h₀⟩), show -(α+1)+1 = -α by ring]
    field_simp
    ring

theorem ramp_mass (ha : 0 < α) (ha' : α < 1) (ht : t-(a+1) = (m:ℝ)) :
    IntervalIntegrable (ramp α t a) volume a (a+1) ∧
    α * (∫ s in a..a+1, ramp α t a s) = D α m := by
  have hp := Nat.cast_nonneg (α := ℝ) m
  have hta : a+1 ≤ t := by linarith
  have he : ramp α t a = fun s => kernel α t s - (m:ℝ) * pole α t s := by
    funext s
    have hpow : (t-s)^(-α) = (t-s)^(-(α+1)) * (t-s) := by
      by_cases hzero : t-s = 0
      · rw [hzero, zero_rpow (neg_ne_zero.mpr ha.ne'), mul_zero]
      · rw [← rpow_add_one hzero, show -(α+1)+1 = -α by ring]
    rw [ramp,kernel,pole,hpow,← ht]
    ring
  obtain ⟨hi,hi'⟩ := pole_mass (z := (m:ℝ)) ha hta (fun h => by linarith)
  have hk := integrable_kernel (a := a) (b := a+1) (t := t) ha'
  rw [he]
  refine ⟨hk.sub hi,?_⟩
  have hm : (∫ s in a..a+1, kernel α t s) = W α m := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ a+1), mass ha' (by linarith),
      W, ht, show t-a = (m:ℝ)+1 by linarith]
  have heq : (1-α) * W α m =
      ((m:ℝ)+1) * ((m:ℝ)+1)^(-α) - (m:ℝ) * (m:ℝ)^(-α) := by
    rw [W,mul_div_cancel₀ _ (sub_pos.mpr ha').ne', W_power ha' (by positivity), W_power ha' hp]
  rw [intervalIntegral.integral_sub hk hi, hm, mul_sub, hi', ht,
    show t-a = (m:ℝ)+1 by linarith, D]
  linarith only [heq]

theorem cell_mass (ha : 0 < α) (ha' : α < 1) (ht : t-(a+1) = (m:ℝ)) (u : ℝ → ℝ) :
    IntervalIntegrable (cellMemory α u t a) volume a (a+1) ∧
    α * (∫ s in a..a+1, cellMemory α u t a s) =
      edge α u t (a+1) - edge α u t a + W α m * (u (a+1)-u a) := by
  have hp := Nat.cast_nonneg (α := ℝ) m
  have hta : a+1 ≤ t := by linarith
  have he : cellMemory α u t a = fun s =>
      (u t-u (a+1)) * pole α t s + (u (a+1)-u a) * ramp α t a s := by
    funext s
    unfold cellMemory line fall ramp
    ring
  obtain ⟨hi,hi'⟩ := pole_mass (z := u t-u (a+1)) ha hta (fun h => by rw [h, sub_self])
  obtain ⟨hj,hj'⟩ := ramp_mass ha ha' ht
  rw [he]
  refine ⟨hi.add (hj.const_mul _),?_⟩
  rw [intervalIntegral.integral_add hi (hj.const_mul _),
    intervalIntegral.integral_const_mul (u (a+1)-u a),
    mul_add, hi', mul_left_comm α (u (a+1)-u a), hj', D, edge, edge,
    show t-a = (m:ℝ)+1 by linarith]
  ring

end NonLocalLib.Application.H7Continue
