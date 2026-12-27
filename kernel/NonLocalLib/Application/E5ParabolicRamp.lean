module

public import NonLocalLib.Application.E5ParabolicSides
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A growing pressure barrier with uniformly bounded velocity in the original variable
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {a b e j s t h k d c p m w l u v A B C D L M K H α β δ κ θ ε q r R : ℝ}

def speed (p q : ℝ) := 4*p*q + 2

def PowerPair (p q : ℝ) := 0 < p ∧ 1 ≤ q ∧ (1 ≤ p ∨ q*p = 1)

theorem pair (hp : 0 < p) : PowerPair p (max 1 p⁻¹) := by
  refine ⟨hp,le_max_left _ _,?_⟩
  rcases le_total 1 p with h|h
  · exact .inl h
  right
  rw [max_eq_right (one_le_inv₀ hp |>.mpr h),inv_mul_cancel₀ hp.ne']

theorem PowerPair.speed_pos (h : PowerPair p q) : 0 < speed p q := by
  have hp := h.1
  have hq := zero_lt_one.trans_le h.2.1
  unfold speed
  positivity

theorem power_unit (hq : 1 ≤ q) (ht : t ∈ Icc (0:ℝ) 1) :
    t^q ≤ t := by
  rcases ht.1.eq_or_lt with he|he
  · rw [← he,Real.zero_rpow (zero_lt_one.trans_le hq).ne']
  simpa using Real.rpow_le_rpow_of_exponent_ge he ht.2 hq

theorem ramp_range (hq : 1 ≤ q) (hL : L ∈ Icc (0:ℝ) A) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    L*t^q ∈ Icc (0:ℝ) (A/2) := by
  refine ⟨mul_nonneg hL.1 (Real.rpow_nonneg ht.1 _),?_⟩
  have ht' := (power_unit hq (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1,by linarith [ht.2]⟩)).trans ht.2
  exact (mul_le_mul hL.2 ht' (Real.rpow_nonneg ht.1 _) (hL.1.trans hL.2)).trans_eq (by ring)

theorem ramp_step (hq : 1 ≤ q) (hL : L ∈ Icc (0:ℝ) A)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1/2) :
    L*t^q - L*s^q ≤ A * (2*q*(t-s)) := by
  have hq' := zero_lt_one.trans_le hq
  have h := slope_top hq' one_pos hs hst (by linarith) (.inl hq)
  rw [Real.one_rpow,mul_one] at h
  rw [← mul_sub]
  exact mul_le_mul hL.2 h (sub_nonneg.mpr (Real.rpow_le_rpow hs hst hq'.le)) (hL.1.trans hL.2)

theorem low_ramp (h : PowerPair p q) (hA : 0 < A) (hb : A ≤ b)
    (hL : L ∈ Icc (0:ℝ) A) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1/2) :
    (b-A+L*t^q)^p - (b-A+L*s^q)^p ≤ speed p q * gauge p b A * (t-s) := by
  obtain ⟨hp,hq,he⟩ := h
  have ht₀ := hs.trans hst
  have hq' := zero_lt_one.trans_le hq
  have hd := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hst hq'.le) hL.1
  have h₁ := ramp_range hq hL ⟨ht₀,ht⟩
  have h₂ := ramp_range hq hL ⟨hs,hst.trans ht⟩
  have hb' := hA.trans_le hb
  have hst' := sub_nonneg.mpr hst
  by_cases hi : 1 ≤ p ∨ b/2 ≤ b-A
  · have h := slope_top hp hb' (by linarith [h₂.1]) (add_le_add_right hd (b-A))
      (by linarith [h₁.2]) (hi.imp_right (fun e => by linarith [h₂.1]))
    rw [add_sub_add_left_eq_sub] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (ramp_step hq hL hs hst ht) (by positivity)).trans ?_)
    unfold speed gauge
    linarith only [show 0 ≤ b^(p-1)*A*(t-s) by positivity]
  push Not at hi
  have h₃ := shift_down hp hi.1.le (sub_nonneg.mpr hb) h₂.1 hd
  have hr := he.resolve_left hi.1.not_ge
  rw [Real.mul_rpow hL.1 (Real.rpow_nonneg ht₀ _),
    Real.mul_rpow hL.1 (Real.rpow_nonneg hs _),← Real.rpow_mul ht₀,
    ← Real.rpow_mul hs,hr,Real.rpow_one,Real.rpow_one,← mul_sub] at h₃
  apply h₃.trans
  apply mul_le_mul_of_nonneg_right _ hst'
  apply (Real.rpow_le_rpow hL.1 (hL.2.trans hb) hp.le).trans
  have he' : b^p = b^(p-1) * b := by
    rw [Real.rpow_sub_one hb'.ne',div_mul_cancel₀ _ hb'.ne']
  rw [he']
  unfold speed gauge
  have hh : b ≤ (4*p*q+2)*A := by linarith [hi.2,show 0 ≤ p*q*A by positivity]
  exact (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hb'.le _)).trans_eq (by ring)

end NonLocalLib.Application.E5Parabolic
