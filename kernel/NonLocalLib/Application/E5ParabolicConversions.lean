module

public import NonLocalLib.Application.E5ParabolicRamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold growth and conversion between time mass and pressure mass
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {a b e j s t h k d c p m w l u v A B C D L M K H α β δ κ θ ε q r R : ℝ}

theorem Side.increment (h : Side b A e j) (hpq : PowerPair p q) (hA : 0 < A) (hb : A ≤ b)
    (hL : L ∈ Icc (0:ℝ) A) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1/2) :
    j*((e+j*(L*t^q))^p-e^p) - j*((e+j*(L*s^q))^p-e^p) ≤
      speed p q * gauge p b A * (t-s) := by
  rcases h with ⟨rfl,rfl⟩|⟨he,rfl⟩
  · simp only [one_mul,sub_sub_sub_cancel_right]
    exact low_ramp hpq hA hb hL hs hst ht
  subst e
  have hp := hpq.1
  have hq := hpq.2.1
  have hq' := zero_lt_one.trans_le hq
  have h₁ := ramp_range hq hL ⟨hs.trans hst,ht⟩
  have h₂ := ramp_range hq hL ⟨hs,hst.trans ht⟩
  have hb' := hA.trans_le hb
  have hd := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hst hq'.le) hL.1
  have h₃ := slope_top hp hb' (by linarith [h₁.2]) (sub_le_sub_left hd b)
    (sub_le_self _ h₂.1) (.inr (by linarith [h₁.2]))
  rw [sub_sub_sub_cancel_left] at h₃
  simp only [neg_one_mul,← sub_eq_add_neg,neg_sub,sub_sub_sub_cancel_left]
  refine h₃.trans ((mul_le_mul_of_nonneg_left (ramp_step hq hL hs hst ht) (by positivity)).trans ?_)
  have hst' := sub_nonneg.mpr hst
  unfold speed gauge
  linarith only [show 0 ≤ b^(p-1)*A*(t-s) by positivity]

theorem Side.convert (h : Side b A e j) (hpq : PowerPair p q) (hA : 0 < A) (hb : A ≤ b)
    (ht : 0 < t) (ht' : t ≤ 1/2) (hu : u ∈ Icc (b-A) b) :
    j*(u^p-e^p) ≤ speed p q * gauge p b A * t +
      (price p * b^(p-1) / t^q) * (j*(u-e)) := by
  have hp := hpq.1
  have hq := hpq.2.1
  have hB := hA.trans_le hb
  have hg := gauge_pos p hA hb
  have hP := price_pos hp
  have hS := hpq.speed_pos
  have hD := h.gap hu
  rcases le_total (j*(u-e)) (A*t^q) with hi|hi
  · have hr := ramp_range hq (show A ∈ Icc (0:ℝ) A from ⟨hA.le,le_rfl⟩) ⟨ht.le,ht'⟩
    have hn := (sub_nonneg.mpr hb).trans (h.level ⟨hr.1,hr.2.trans (by linarith)⟩).1
    have he : j*(e+j*(A*t^q)-e) = A*t^q := by rw [add_sub_cancel_left,← mul_assoc,h.square,one_mul]
    have hv := h.increment hpq hA hb ⟨hA.le,le_rfl⟩ le_rfl ht.le ht'
    rw [Real.zero_rpow (zero_lt_one.trans_le hq).ne',mul_zero,mul_zero,add_zero,
      sub_self,mul_zero,sub_zero,sub_zero] at hv
    exact (h.compare hp ((sub_nonneg.mpr hb).trans hu.1) hn (hi.trans_eq he.symm)).trans
      (hv.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hD.1)))
  apply ((h.value hp hb hu).2.trans (span_upper hp hA hb)).trans
  apply le_add_of_nonneg_of_le (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ price p*b^(p-1)/t^q))
  unfold gauge
  exact le_of_eq (by field_simp)

end NonLocalLib.Application.E5Parabolic
