module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform estimates for the inverse pressure on positive intervals

Here p = 1/m, b is the pressure ceiling and A is the width. The lower secant bound need only use the upper half of the interval.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {a b s t h k d c p m w l u v A B C D L M K H α β δ κ θ ε q r R : ℝ}

theorem secant (hp : 0 < p) (ha : 0 ≤ a) (hab : a < b) :
    ∃ c ∈ Ioo a b, b^p - a^p = p*c^(p-1)*(b-a) := by
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope (fun x => x^p)
    (fun x => p*x^(p-1)) hab
    (continuous_id'.rpow_const (fun _ => Or.inr hp.le)).continuousOn
    (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (ha.trans_lt hx.1).ne'))
  exact ⟨c,hc,((eq_div_iff (sub_pos.mpr hab).ne').mp h).symm⟩

theorem shift_down (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 ≤ a)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    (a+t)^p - (a+s)^p ≤ t^p - s^p := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope (fun x => (a+x)^p - x^p)
    (fun x => p*(a+x)^(p-1) - p*x^(p-1)) ht (by
      exact (((continuous_const.add continuous_id').rpow_const
        (fun _ => Or.inr hp.le)).sub
        (continuous_id'.rpow_const (fun _ => Or.inr hp.le))).continuousOn)
    (by
      intro x hx
      have hx' := hs.trans_lt hx.1
      apply HasDerivAt.sub
      · simpa using (((hasDerivAt_id' x).const_add a).rpow_const
          (p:=p) (Or.inl (by positivity)))
      exact Real.hasDerivAt_rpow_const (Or.inl hx'.ne'))
  have h₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (hs.trans_lt hc.1) (le_add_of_nonneg_left ha) (sub_nonpos.mpr hp')) hp.le
  have h₂ := (eq_div_iff (sub_pos.mpr ht).ne').mp h
  linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) (sub_nonneg.mpr ht.le)]

theorem slope_top (hp : 0 < p) (hb : 0 < b)
    (ha : 0 ≤ s) (ht : s ≤ t) (hu : t ≤ b) (he : 1 ≤ p ∨ b/2 ≤ s) :
    t^p - s^p ≤ 2*p*b^(p-1)*(t-s) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  obtain ⟨c,hc,h⟩ := secant hp ha ht
  have hc' := ha.trans_lt hc.1
  have hb' := hc.2.le.trans hu
  rw [h]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ht.le)
  rcases he with he|he
  · have h₁ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hc'.le hb' (sub_nonneg.mpr he)) hp.le
    exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [Real.rpow_sub_one hc'.ne',Real.rpow_sub_one hb.ne']
  have h₁ : c^p / c ≤ b^p / (b/2) := div_le_div₀ (by positivity)
    (Real.rpow_le_rpow hc'.le hb' hp.le) (by positivity) (he.trans hc.1.le)
  apply (mul_le_mul_of_nonneg_left h₁ hp.le).trans_eq
  ring

def lower (p : ℝ) := p * ((1/2:ℝ)^p) / 2

theorem lower_pos (hp : 0 < p) : 0 < lower p := by unfold lower; positivity

theorem span_lower (hp : 0 < p) (hA : 0 < A) (hB : A ≤ b) :
    lower p * b^(p-1)*A ≤ b^p - (b-A)^p := by
  have hb := hA.trans_le hB
  obtain ⟨c,hc,h⟩ := secant hp (show 0 ≤ b - A/2 by linarith) (by linarith : b-A/2 < b)
  apply le_trans _ (sub_le_sub_left (Real.rpow_le_rpow (sub_nonneg.mpr hB)
    (by linarith : b-A ≤ b-A/2) hp.le) (b^p))
  have hc' : 0 < c := by linarith [hc.1]
  rw [h,Real.rpow_sub_one hc'.ne',Real.rpow_sub_one hb.ne']
  have h₁ := div_le_div₀ (by positivity : 0 ≤ c^p) (Real.rpow_le_rpow (by positivity : 0 ≤ (1/2:ℝ)*b)
    (by linarith [hc.1] : (1/2)*b ≤ c) hp.le) hc' hc.2.le
  rw [Real.mul_rpow (by norm_num) hb.le] at h₁
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hp.le)
    (by linarith : 0 ≤ b-(b-A/2)))
  unfold lower
  exact le_of_eq (by ring)

end NonLocalLib.Application.E5Parabolic
