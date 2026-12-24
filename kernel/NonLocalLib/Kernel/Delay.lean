module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Relative error from a delayed power profile

A comparison between a profile and its time translate gives a sharp
1/t bound. The estimates also cover the shifted logarithmic time
variable. All powers have real exponents.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Delay

open Real Filter Topology

def value (β S t : ℝ) := S / t^β
def ratio (β d t : ℝ) := (t/(t+d))^β

variable {β d t S u : ℝ}

theorem translate (ht : 0 < t) (hd : 0 ≤ d) (β : ℝ) :
    ratio β d t = ((1+d/t)^β)⁻¹ := by
  have h : t/(t+d) = (1+d/t)⁻¹ := by field_simp
  rw [ratio,h,inv_rpow (by positivity)]

theorem deficit (ht : 0 < t) (hd : 0 ≤ d) (hb : 0 ≤ β) :
    1 - ratio β d t ≤ β * (d/t) := by
  have h := log_le_sub_one_of_pos (show 0 < 1+d/t by positivity)
  have h' := add_one_le_exp (-(log (1+d/t) * β))
  rw [translate ht hd,rpow_def_of_pos (by positivity),← exp_neg]
  linarith only [h',mul_le_mul_of_nonneg_left h hb]

theorem identity (ht : 0 < t) (hd : 0 ≤ d) (β S : ℝ) :
    value β S (t+d) = value β S t * ratio β d t := by
  rw [value,value,ratio,div_rpow ht.le (by positivity)]
  have hp := rpow_pos_of_pos ht β
  field_simp

theorem relative (ht : 0 < t) (hd : 0 ≤ d) (hb : 0 ≤ β) (hS : 0 < S)
    (lo : value β S (t+d) ≤ u) (hi : u ≤ value β S t) :
    |u / value β S t - 1| ≤ β * (d/t) := by
  have h : 0 < value β S t := by unfold value; positivity
  rw [identity ht hd,mul_comm] at lo
  have a := (le_div_iff₀ h).mpr lo
  have b := (div_le_one h).mpr hi
  rw [abs_of_nonpos (sub_nonpos.mpr b)]
  linarith only [a,deficit ht hd hb]

theorem stated (ht : 0 < t) (hd : 0 ≤ d) (h : d ≤ t)
    (hb : 0 ≤ β) (hS : 0 < S) (lo : value β S (t+d) ≤ u) (hi : u ≤ value β S t) :
    |u / value β S t - 1| ≤ (2*β)*(d/(t+d)) := by
  apply (relative ht hd hb hS lo hi).trans
  rw [mul_comm 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  rw [← mul_div_assoc,div_le_div_iff₀ ht (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h hd]

theorem absolute (ht : 0 < t) (hd : 0 ≤ d) (hb : 0 ≤ β) (hS : 0 ≤ S)
    (lo : value β S (t+d) ≤ u) (hi : u ≤ value β S t) :
    |t^β * u - S| ≤ β * (d/t) * S := by
  have h := rpow_pos_of_pos ht β
  rw [identity ht hd,value] at lo
  rw [value] at hi
  have le : t^β * u ≤ S := by rw [mul_comm]; exact (le_div_iff₀ h).mp hi
  have ge : S * ratio β d t ≤ t^β*u := by
    rw [div_mul_eq_mul_div] at lo
    rw [mul_comm (t^β)]
    exact (div_le_iff₀ h).mp lo
  rw [abs_of_nonpos (sub_nonpos.mpr le)]
  linarith only [ge,mul_le_mul_of_nonneg_right (deficit ht hd hb) hS]

theorem shifted (ht : 1 ≤ t) (hd : 0 ≤ d) (hb : 0 ≤ β) (hS : 0 ≤ S)
    (lo : value β S (t+d) ≤ u) (hi : u ≤ value β S t) :
    |(1+t)^β * u - S| ≤ (2 * β * (d+2^β) * exp (-log (1+t))) * S := by
  have t0 := zero_lt_one.trans_le ht
  have ht' := rpow_pos_of_pos t0 β
  have hu : 0 ≤ u := le_trans (by unfold value; positivity) lo
  have low := (abs_le.mp (absolute t0 hd hb hS lo hi)).1
  have hmore := mul_le_mul_of_nonneg_right
    (rpow_le_rpow t0.le (show t ≤ 1+t by linarith) hb) hu
  let M := (1+1/t)^β
  have m0 : 0 < M := by unfold M; positivity
  have m1 : M ≤ 2^β :=
    rpow_le_rpow (by positivity) (by linarith [(div_le_one t0).mpr ht]) hb
  have cmp := deficit t0 (by norm_num : (0:ℝ) ≤ 1) hb
  rw [translate t0 (by norm_num : (0:ℝ) ≤ 1)] at cmp
  have m2 : M-1 ≤ 2^β * (β * (1/t)) := by
    have h := mul_le_mul_of_nonneg_left cmp m0.le
    change M * (1-M⁻¹) ≤ M * _ at h
    rw [mul_sub,mul_one,mul_inv_cancel₀ m0.ne'] at h
    exact h.trans (mul_le_mul_of_nonneg_right m1 (by positivity))
  have eq : (1+t)^β = M * t^β := by
    have e : 1+t = (1+1/t)*t := by field_simp; ring
    rw [e,mul_rpow (by positivity) t0.le]
  have hhi : (1+t)^β * u ≤ M * S := by
    rw [eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      rw [mul_comm]; exact (le_div_iff₀ ht').mp hi) m0.le
  have htime : 1/t ≤ 2 * exp (-log (1+t)) := by
    rw [exp_neg,exp_log (by positivity)]
    field_simp
    linarith
  have hc : β * (d+2^β) * (1/t) * S ≤ 2 * β * (d+2^β) * exp (-log (1+t)) * S := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htime (show 0 ≤ β * (d+2^β) by positivity)) hS
    linarith only [h]
  apply le_trans _ hc
  rw [abs_le]
  constructor
  · rw [div_eq_mul_inv] at low
    rw [one_div]
    linarith only [low,hmore,show 0 ≤ β * 2^β * t⁻¹ * S by positivity]
  · linarith only [hhi,mul_le_mul_of_nonneg_right m2 hS,show 0 ≤ β*d*(1/t)*S by positivity]

end NonLocalLib.Kernel.Delay
