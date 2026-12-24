module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Principal values along a chord

The half-order Laplacian of the semicircle profile on (−1, 1) has constant
principal value. We keep the singular terms until both rays are added with
the same exclusion radius. The ray integrals include the exterior tails.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Real

namespace NonLocalLib.Kernel.PrincipalValue

/-- Real.sqrt is zero outside the unit interval for this radicand. -/
def cap (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

theorem continuous_cap : Continuous cap :=
  (continuous_const.sub (continuous_id.pow 2)).sqrt

theorem cap_nonneg (x : ℝ) : 0 ≤ cap x := Real.sqrt_nonneg _

theorem cap_le_one (x : ℝ) : cap x ≤ 1 := by
  unfold cap
  exact Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg x))

@[simp] theorem cap_neg (x : ℝ) : cap (-x) = cap x := by
  rw [cap, cap, neg_sq]

theorem cap_zero {x : ℝ} (h : 1 ≤ x) : cap x = 0 :=
  Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (one_le_pow₀ h))

variable {x y ε : ℝ}

theorem radicand (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - x ^ 2 := by
  nlinarith only [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]

theorem cap_pos (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < cap x :=
  Real.sqrt_pos.mpr (radicand hx)

theorem cap_sq (hx : x ∈ Ioo (-1 : ℝ) 1) : cap x ^ 2 = 1 - x ^ 2 :=
  Real.sq_sqrt (radicand hx).le

theorem deriv_cap (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt cap (-x / cap x) x := by
  have d := (((hasDerivAt_id' x).pow 2).const_sub 1).sqrt (radicand hx).ne'
  convert d using 1
  all_goals first | rfl | (unfold cap; norm_num; ring)

/-- A strictly positive factor in the logarithmic antiderivative. -/
def den (x y : ℝ) : ℝ := 1 - x * y + cap x * cap y

theorem den_pos (hx : x ∈ Ioo (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    0 < den x y := by
  have le := mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg x)
  rw [← abs_mul, mul_one] at le
  have small := (le_abs_self (x * y)).trans_lt (le.trans_lt (abs_lt.mpr hx))
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr small)
    (mul_nonneg (cap_nonneg _) (cap_nonneg _))

/-- A primitive away from the pole, valid up to the right endpoint. -/
def primitive (x y : ℝ) : ℝ :=
  (cap y - cap x) / (y - x) + Real.arcsin y +
    (x / cap x) * (Real.log (y - x) - Real.log (den x y))

theorem deriv_primitive (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Ioo (-1 : ℝ) 1) (ne : y ≠ x) :
    HasDerivAt (primitive x) ((cap x - cap y) / (y - x) ^ 2) y := by
  have dx := (cap_pos hx).ne'
  have dy := (cap_pos hy).ne'
  have d := sub_ne_zero.mpr ne
  have dp := (den_pos hx (Ioo_subset_Icc_self hy)).ne'
  have lin := (hasDerivAt_id' y).sub_const x
  have denom : HasDerivAt (den x) (-(x * 1) + cap x * (-y / cap y)) y :=
    (((hasDerivAt_id' y).const_mul x).const_sub 1).add ((deriv_cap hy).const_mul (cap x))
  have logd : HasDerivAt (fun z => Real.log (z - x) - Real.log (den x z))
      (cap x / ((y - x) * cap y)) y := by
    convert (lin.log d).sub (denom.log dp) using 1
    field_simp
    unfold den
    ring_nf
    rw [cap_sq hx, cap_sq hy]
    ring
  have arcs : HasDerivAt Real.arcsin (1 / cap y) y :=
    Real.hasDerivAt_arcsin hy.1.ne' hy.2.ne
  have diff := ((deriv_cap hy).sub_const (cap x)).div lin d
  convert (diff.add arcs).add (logd.const_mul (x / cap x)) using 1
  · rfl
  · field_simp
    ring

/-- Remove the pole from the primitive after isolating its logarithm. -/
def regular (x y : ℝ) : ℝ :=
  -(y + x) / (cap y + cap x) + Real.arcsin y - (x / cap x) * Real.log (den x y)

theorem regular_eq (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Ioo (-1 : ℝ) 1) (ne : y ≠ x) :
    primitive x y = regular x y + (x / cap x) * Real.log (y - x) := by
  have q : (cap y - cap x) / (y - x) = -(y + x) / (cap y + cap x) := by
    rw [div_eq_div_iff (sub_ne_zero.mpr ne) (add_pos (cap_pos hy) (cap_pos hx)).ne']
    nlinarith only [cap_sq hx, cap_sq hy]
  rw [primitive, regular, q]
  ring

theorem regular_neg (x y : ℝ) : regular (-x) (-y) = -regular x y := by
  unfold regular den
  rw [cap_neg, cap_neg, Real.arcsin_neg, neg_mul_neg]
  ring

theorem continuousAt_regular (hx : x ∈ Ioo (-1 : ℝ) 1) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ => regular p.1 p.2) (x, y) := by
  have cp : ContinuousAt (fun p : ℝ × ℝ => cap p.1) (x, y) := (continuous_cap.comp continuous_fst).continuousAt
  have cq : ContinuousAt (fun p : ℝ × ℝ => cap p.2) (x, y) := (continuous_cap.comp continuous_snd).continuousAt
  have dd : Continuous (fun p : ℝ × ℝ => den p.1 p.2) :=
    (continuous_const.sub (continuous_fst.mul continuous_snd)).add
      ((continuous_cap.comp continuous_fst).mul (continuous_cap.comp continuous_snd))
  exact ((((continuous_snd.add continuous_fst).neg.continuousAt.div
    (cq.add cp) (add_pos (cap_pos hy) (cap_pos hx)).ne').add
    (Real.continuous_arcsin.comp continuous_snd).continuousAt).sub
    ((continuous_fst.continuousAt.div cp (cap_pos hx).ne').mul
      (dd.continuousAt.log (den_pos hx (Ioo_subset_Icc_self hy)).ne')))

/-- One ray, before integration. -/
def ray (x t : ℝ) : ℝ := (cap x - cap (x + t)) / t ^ 2

/-- The truncated rays are absolutely integrable at infinity. -/
theorem ray_integrable (x : ℝ) (hε : 0 < ε) : IntegrableOn (ray x) (Ioi ε) := by
  have cmp := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hε
  apply cmp.mono'
  · exact ((measurable_const.sub
      (continuous_cap.measurable.comp (measurable_const.add measurable_id))).div
        (measurable_id.pow_const 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have pos := (hε.trans ht)
    rw [ray, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t),
      Real.rpow_neg pos.le, Real.rpow_two, ← one_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact abs_le.mpr ⟨by linarith only [cap_nonneg x, cap_le_one (x + t)],
      by linarith only [cap_nonneg (x + t), cap_le_one x]⟩

theorem ray_tail (hx : x < 1) :
    (∫ t in Ioi (1 - x), ray x t) = cap x / (1 - x) := by
  have pos := sub_pos.mpr hx
  have eq : EqOn (ray x) (fun t => cap x * t ^ (-2 : ℝ)) (Ioi (1 - x)) := by
    intro t ht
    have pt : 0 < t := pos.trans ht
    have right : 1 ≤ x + t := by linarith only [show 1 - x < t from ht]
    rw [ray, cap_zero right, sub_zero]
    dsimp only
    rw [Real.rpow_neg pt.le, Real.rpow_two, div_eq_mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioi eq, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) pos]
  norm_num [Real.rpow_neg pos.le, div_eq_mul_inv]

theorem primitive_continuousAt (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) (ne : y ≠ x) :
    ContinuousAt (primitive x) y := by
  have d : ContinuousAt (fun t : ℝ => t - x) y := continuousAt_id.sub continuousAt_const
  have w := continuous_cap.continuousAt (x := y)
  have gap : ContinuousAt (den x) y := (continuousAt_const.sub
    (continuousAt_const.mul continuousAt_id)).add (continuousAt_const.mul w)
  exact (((w.sub continuousAt_const).div d (sub_ne_zero.mpr ne)).add
    Real.continuous_arcsin.continuousAt).add (continuousAt_const.mul
      ((d.log (sub_ne_zero.mpr ne)).sub (gap.log (den_pos hx hy).ne')))

/-- The right ray includes the interaction with the unbounded exterior. -/
theorem ray_integral (hx : x ∈ Ioo (-1 : ℝ) 1) (hε : 0 < ε) (small : ε < 1 - x) :
    (∫ t in Ioi ε, ray x t) = π / 2 - primitive x (x + ε) := by
  have plus (t : ℝ) : ContinuousAt (fun u : ℝ => x + u) t :=
    continuousAt_const.add continuousAt_id
  have inside (t : ℝ) (ht : t ∈ Icc ε (1 - x)) : x < x + t :=
    lt_add_of_pos_right x (hε.trans_le ht.1)
  have cont : ContinuousOn (fun t => primitive x (x + t)) (Icc ε (1 - x)) := by
    intro t ht
    have bounds : x + t ∈ Icc (-1 : ℝ) 1 :=
      ⟨(hx.1.trans (inside t ht)).le, by linarith only [ht.2]⟩
    exact ((primitive_continuousAt hx bounds (inside t ht).ne').comp (plus t)).continuousWithinAt
  have deriv (t : ℝ) (ht : t ∈ Ioo ε (1 - x)) :
      HasDerivAt (fun u => primitive x (x + u)) (ray x t) t := by
    have lt := inside t (Ioo_subset_Icc_self ht)
    have bounds : x + t ∈ Ioo (-1 : ℝ) 1 :=
      ⟨hx.1.trans lt, by linarith only [ht.2]⟩
    simpa only [Function.comp_def, ray, add_sub_cancel_left, mul_one] using
      (deriv_primitive hx bounds lt.ne').comp t ((hasDerivAt_id' t).const_add x)
  have int : IntervalIntegrable (ray x) volume ε (1 - x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le small.le).mpr
      ((ray_integrable x hε).mono_set Ioc_subset_Ioi_self)
  have endval : primitive x 1 = π / 2 - cap x / (1 - x) := by
    rw [primitive, den, cap_zero le_rfl, Real.arcsin_one, mul_one, mul_zero, add_zero,
      sub_self, mul_zero]
    ring
  rw [← intervalIntegral.integral_interval_add_Ioi' int
      (ray_integrable x (sub_pos.mpr hx.2)), ray_tail hx.2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le small.le cont deriv int,
    add_sub_cancel, endval]
  ring

/-- The two logarithmic singularities cancel with an identical cutoff.
This formula keeps the regular remainder explicit for a later uniform
limit in the direction of a chord. -/
theorem paired_rays (hx : x ∈ Ioo (-1 : ℝ) 1) (hε : 0 < ε)
    (right : ε < 1 - x) (left : ε < 1 + x) :
    (∫ t in Ioi ε, ray x t) + (∫ t in Ioi ε, ray (-x) t) =
      π + regular x (x - ε) - regular x (x + ε) := by
  have hn : -x ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  have inside : x + ε ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith only [hε, hx.1], by linarith only [right]⟩
  have opposite : -x + ε ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith only [hε, hx.2], by linarith only [left]⟩
  rw [ray_integral hx hε right, ray_integral hn hε (by linarith only [left]),
    regular_eq hx inside (ne_of_gt (lt_add_of_pos_right _ hε)),
    regular_eq hn opposite (ne_of_gt (lt_add_of_pos_right _ hε)),
    add_sub_cancel_left, add_sub_cancel_left, show -x + ε = -(x - ε) by ring,
    regular_neg, cap_neg]
  ring

end NonLocalLib.Kernel.PrincipalValue
