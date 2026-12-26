module

public import NonLocalLib.Application.N14BarrierMargin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N14 · Moment selected by the exterior zero barrier

The scaled one-sided Lévy density is integrated against a lower bound
for the paired difference. At distances above two both shifted samples
are exterior; the extra four units there are essential in the estimate.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N14.Quadrature

open Real Set MeasureTheory

def wall (y : ℝ) := 2 * min (y^2) 1 + if 2 < y then 4 else 0

theorem wall_nonneg (y : ℝ) : 0 ≤ wall y := by
  unfold wall
  split <;> positivity

theorem wall_le (y : ℝ) : wall y ≤ 6 := by
  unfold wall
  split <;> linarith [min_le_right (y^2) (1:ℝ)]

theorem wall_cont {y : ℝ} (hy : y ≠ 2) : ContinuousAt wall y := by
  apply ContinuousAt.add (by fun_prop : ContinuousAt (fun s : ℝ => 2 * min (s^2) 1) y)
  rcases lt_or_gt_of_ne hy with h | h
  · refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [gt_mem_nhds h] with s hs
    exact (ite_eq_right (not_lt_of_ge (le_of_lt hs))).symm
  · refine (continuousAt_const (y := (4:ℝ))).congr ?_
    filter_upwards [lt_mem_nhds h] with s hs
    exact (ite_eq_left hs).symm

def powerOn (s : Set ℝ) (p : ℝ) : ℝ → ℝ := s.indicator (fun y => y^p)

def density (a y : ℝ) :=
  2 * powerOn (Ioc 0 1) (1-a) y +
  2 * powerOn (Ioi 1) (-(1+a)) y +
  4 * powerOn (Ioi 2) (-(1+a)) y

theorem density_eq (a : ℝ) {y : ℝ} (hy : 0 < y) :
    density a y = y^(-(1+a)) * wall y := by
  unfold density powerOn wall
  rcases le_or_gt y 1 with h | h
  · have e : y^(1-a) = y^(-(1+a)) * y^2 := by
      conv_lhs => rw [show 1-a = -(1+a)+(2:ℝ) by ring, rpow_add hy]
      norm_num
    rw [indicator_of_mem (show y ∈ Ioc 0 1 from ⟨hy,h⟩),
      indicator_of_notMem (show y ∉ Ioi 1 from not_lt_of_ge h),
      indicator_of_notMem (show y ∉ Ioi 2 from not_lt_of_ge (by linarith)),
      ite_eq_right (by linarith : ¬ 2 < y), min_eq_left (by nlinarith : y^2 ≤ 1)]
    rw [e]; ring
  · rw [indicator_of_notMem (show y ∉ Ioc 0 1 from fun k => (not_le.mpr h) k.2),
      indicator_of_mem (show y ∈ Ioi 1 from h),
      min_eq_right (by nlinarith : 1 ≤ y^2)]
    by_cases h₂ : 2 < y
    · rw [indicator_of_mem (show y ∈ Ioi 2 from h₂), ite_eq_left h₂]; ring
    · rw [indicator_of_notMem (show y ∉ Ioi 2 from h₂), ite_eq_right h₂]; ring

theorem density_zero (a : ℝ) {y : ℝ} (hy : y ≤ 0) : density a y = 0 := by
  unfold density powerOn
  rw [indicator_of_notMem (show y ∉ Ioc 0 1 from fun h => (not_lt.mpr hy) h.1),
    indicator_of_notMem (show y ∉ Ioi 1 from not_lt.mpr (by linarith)),
    indicator_of_notMem (show y ∉ Ioi 2 from not_lt.mpr (by linarith))]
  ring

theorem density_positive (a y : ℝ) : 0 ≤ density a y := by
  rcases le_or_gt y 0 with h|h
  · exact (density_zero a h).ge
  · rw [density_eq a h]
    exact mul_nonneg (by positivity) (wall_nonneg y)

theorem inner_integrable {a : ℝ} (ha : a < 2) :
    Integrable (powerOn (Ioc 0 1) (1-a)) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))

theorem tail_integrable {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Integrable (powerOn (Ioi c) (-(1+a))) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc)

theorem density_integrable {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    Integrable (density a) :=
  (((inner_integrable hb).const_mul 2).add
    ((tail_integrable ha zero_lt_one).const_mul 2)).add
      ((tail_integrable ha (by norm_num : (0:ℝ) < 2)).const_mul 4)

theorem inner_value {a : ℝ} (ha : a < 2) :
    (∫ y, powerOn (Ioc 0 1) (1-a) y) = 1/(2-a) := by
  unfold powerOn
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)), one_rpow, zero_rpow (by linarith)]
  rw [sub_zero, show 1-a+1 = 2-a by ring]

theorem tail_value {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (∫ y, powerOn (Ioi c) (-(1+a)) y) = c^(-a)/a := by
  unfold powerOn
  rw [integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by linarith) hc,
    show -(1+a)+1 = -a by ring, neg_div_neg_eq]

theorem density_margin {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    1 < factor a * ∫ y, density a y := by
  have t := tail_integrable ha (by norm_num : (0:ℝ) < 2)
  have s := tail_integrable ha zero_lt_one
  have i := inner_integrable hb
  have h12 : Integrable (fun y => 2 * powerOn (Ioc 0 1) (1-a) y +
      2 * powerOn (Ioi 1) (-(1+a)) y) := (i.const_mul 2).add (s.const_mul 2)
  unfold density
  rw [integral_add h12 (t.const_mul 4),
    integral_add (i.const_mul 2) (s.const_mul 2), integral_const_mul,
    integral_const_mul, integral_const_mul, inner_value hb, tail_value ha zero_lt_one,
    tail_value ha (by norm_num : (0:ℝ) < 2), one_rpow]
  apply (explicit_margin ha hb).trans_eq
  ring

end NonLocalLib.Application.N14.Quadrature
