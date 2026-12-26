module

public import NonLocalLib.Application.G8Shrinking
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A continuously differentiable contraction with a prescribed fixed interval

Calder and Slepčev, arXiv:1810.04351v2, (44), PDF p. 13.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal ContDiff


namespace Saturation

variable (l h : ℝ)

/-- Unit speed on [l,h] and strictly smaller positive speed outside. -/
def speed (x : ℝ) := (1 + (max (l - x) 0 + max (x - h) 0))⁻¹

def clamp (x : ℝ) := l + ∫ t in l..x, speed l h t

theorem continuous_speed : Continuous (speed l h) := by
  unfold speed
  refine (continuous_const.add (((continuous_const.sub continuous_id).max continuous_const).add
    ((continuous_id.sub continuous_const).max continuous_const))).inv₀ ?_
  intro x
  exact (show 0 < (1:ℝ) + (max (l - x) 0 + max (x - h) 0) by positivity).ne'

theorem range_speed (x : ℝ) : speed l h x ∈ Icc (0:ℝ) 1 := by
  unfold speed
  refine ⟨by positivity, inv_le_one_of_one_le₀ ?_⟩
  exact le_add_of_nonneg_right (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem norm_speed (x : ℝ) : ‖speed l h x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (range_speed l h x).1]
  exact (range_speed l h x).2

theorem derivative (x : ℝ) : HasDerivAt (clamp l h) (speed l h x) x := by
  have hc := continuous_speed l h
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable l x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add l

theorem smooth : ContDiff ℝ 1 (clamp l h) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (derivative l h x).differentiableAt, ?_⟩
  rw [show deriv (clamp l h) = speed l h from funext fun x => (derivative l h x).deriv]
  exact continuous_speed l h

theorem contraction (x y : ℝ) : ‖clamp l h x - clamp l h y‖ ≤ ‖x-y‖ := by
  have hc : LipschitzWith 1 (clamp l h) := by
    apply lipschitzWith_of_nnNorm_deriv_le (smooth l h |>.differentiable one_ne_zero)
    intro t
    rw [(derivative l h t).deriv]
    exact_mod_cast norm_speed l h t
  simpa [dist_eq_norm] using hc.dist_le_mul x y

theorem speed_lt {x : ℝ} (hx : x ∉ Icc l h) : speed l h x < 1 := by
  have hp : 0 < max (l - x) 0 + max (x - h) 0 := by
    simp only [mem_Icc,not_and] at hx
    rcases lt_or_ge x l with ht|ht
    · exact add_pos_of_pos_of_nonneg ((sub_pos.mpr ht).trans_le (le_max_left _ _))
        (le_max_right _ _)
    exact add_pos_of_nonneg_of_pos (le_max_right _ _)
      ((sub_pos.mpr (lt_of_not_ge (hx ht))).trans_le (le_max_left _ _))
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 hp)

theorem fixed_iff (x : ℝ) (hl : l ≤ h) : clamp l h x = x ↔ x ∈ Icc l h := by
  constructor
  · intro he
    by_contra hn
    have hs := speed_lt l h hn
    have hlt (a b c : ℝ) (hlt' : a < b) (hm : c ∈ Icc a b) (hc : speed l h c < 1) :
        (∫ t in a..b, speed l h t) < b-a := by
      have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (g := fun _ => 1) hlt' (continuous_speed l h).continuousOn continuousOn_const
        (fun t _ => (range_speed l h t).2) ⟨c,hm,hc⟩
      simpa using hh
    unfold clamp at he
    rcases lt_or_ge x l with hx|hx
    · rw [intervalIntegral.integral_symm] at he
      linarith [hlt _ _ x hx (left_mem_Icc.mpr hx.le) hs]
    have hr : l < x := lt_of_le_of_ne hx (by rintro rfl; exact hn (left_mem_Icc.mpr hl))
    linarith [hlt _ _ x hr (right_mem_Icc.mpr hr.le) hs]
  intro hx
  have hfun : EqOn (speed l h) (fun _ => 1) (uIcc l x) := by
    rw [uIcc_of_le hx.1]
    intro t ht
    simp [speed, max_eq_right (sub_nonpos.mpr ht.1),max_eq_right (sub_nonpos.mpr (ht.2.trans hx.2))]
  rw [clamp,intervalIntegral.integral_congr hfun]
  simp

end Saturation

end NonLocalLib.Application.G8.Balls.Variational
