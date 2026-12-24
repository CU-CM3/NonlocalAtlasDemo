module

public import NonLocalLib.Kernel.CaputoCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-cell bounds for an initial layer

An order-α derivative may grow as s^(α−1) at zero. On a first
cell (0,b], bound the product of this growth with (t−s)^(−α),
allowing b=t. Both singular factors are treated as integrable
functions on their respective sides of the interval.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.CaputoInitial
open Set MeasureTheory Real CaputoCell

variable {α b t M : ℝ} {u v : ℝ → ℝ}

/-- Exact mass of the initial growth envelope. -/
theorem initial_mass (ha : 0 < α) (hb : 0 < b) :
    (∫ s in Ioc 0 b, s^(α-1)) = b^α / α := by
  rw [← intervalIntegral.integral_of_le hb.le,
    integral_rpow (Or.inl (show -1 < α-1 by linarith)),
    sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]

/-- The first interval's share of the terminal kernel. -/
theorem prefix_mass (ha : 0 < α) (ha' : α < 1) (hb : 0 < b) (ht : b ≤ t) :
    (∫ s in Ioc 0 b, kernel α t s) ≤ b*t^(-α)/(1-α) := by
  have hpos := hb.trans_le ht
  have h : (t-b)*t^(-α) ≤ (t-b)^(1-α) := by
    rcases ht.eq_or_lt with hbt|hbt
    · rw [hbt, sub_self, zero_mul, Real.zero_rpow (sub_pos.mpr ha').ne']
    rw [show (1:ℝ)-α = -α+1 by ring, rpow_add_one (sub_pos.mpr hbt).ne', mul_comm]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (sub_pos.mpr hbt)
      (sub_le_self _ hb.le) (neg_nonpos.mpr ha.le)) (sub_nonneg.mpr ht)
  rw [mass ha' hb.le, sub_zero]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr ha'.le)
  rw [show t^(1-α) = t^(-α)*t by
    rw [show (1:ℝ)-α = -α+1 by ring, rpow_add_one hpos.ne']]
  linarith

theorem integrable_power (ha : 0 < α) (b : ℝ) :
    IntegrableOn (fun s => s^(α-1)) (Ioc 0 b) :=
  (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b)
    (show -1 < α-1 by linarith)).1

/-- Integrate the derivative to bound the first secant, even when
the derivative need not extend continuously to zero. -/
theorem initial_average (ha : 0 < α) (hb : 0 < b)
    (hu : ContinuousOn u (Icc 0 b)) (hv : ContinuousOn v (Ioc 0 b))
    (hd : ∀ s ∈ Ioo 0 b, HasDerivAt u (v s) s)
    (bound : ∀ s ∈ Ioc 0 b, |v s| ≤ M*s^(α-1)) :
    |average u 0 b| ≤ (M/α)*b^(α-1) := by
  have h : ∀ᵐ s ∂(volume.restrict (Ioc 0 b)), ‖v s‖ ≤ M*s^(α-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact bound _ hs
  have hi := (integrable_power ha b).integrable.const_mul M
  have hvi : IntervalIntegrable v volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
      (hi.mono' (hv.aestronglyMeasurable measurableSet_Ioc) h)
  have e := norm_integral_le_of_norm_le hi h
  rw [Real.norm_eq_abs, integral_const_mul, initial_mass ha hb,
    ← intervalIntegral.integral_of_le hb.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hu hd hvi] at e
  rw [CaputoCell.average, sub_zero, abs_div, abs_of_pos hb, div_le_iff₀ hb]
  refine e.trans_eq ?_
  rw [mul_assoc, ← rpow_add_one hb.ne', sub_add_cancel]
  ring

/-- An integrable majorant valid on the entire cell. The bound
uses the left singularity on the left half, the right singularity
on the right half. -/
theorem product_bound (ha : 0 < α) (ha' : α < 1) (hb : 0 < b) (ht : b ≤ t)
    {s : ℝ} (hs : s ∈ Ioc 0 b) :
    kernel α t s * s^(α-1) ≤
      (2^α * t^(-α)) * s^(α-1) + (2^(1-α) * b^(α-1)) * kernel α t s := by
  have ht' := hb.trans_le ht
  have hk : 0 ≤ kernel α t s := rpow_nonneg (sub_nonneg.mpr (hs.2.trans ht)) _
  have hsp := rpow_nonneg hs.1.le (α-1)
  rcases le_total s (b/2) with h|h
  · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ hsp) (by positivity)
    have e : (t/2)^(-α) = 2^α * t^(-α) := by
      rw [div_rpow ht'.le (by norm_num), Real.rpow_neg (show (0:ℝ) ≤ 2 by norm_num),
        div_inv_eq_mul, mul_comm]
    rw [← e]
    exact rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr ha.le)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [mul_comm (kernel α t s)]
    apply mul_le_mul_of_nonneg_right _ hk
    have e : (b/2)^(α-1) = 2^(1-α)*b^(α-1) := by
      rw [div_rpow hb.le (by norm_num), show (1:ℝ)-α = -(α-1) by ring,
        Real.rpow_neg (show (0:ℝ) ≤ 2 by norm_num), div_eq_mul_inv, mul_comm]
    rw [← e]
    exact rpow_le_rpow_of_nonpos (by positivity) h (sub_nonpos.mpr ha'.le)

/-- Constant in the two-endpoint integral bound. -/
def factor (α : ℝ) := 2^α / α + 2^(1-α) / (1-α)

theorem factor_nonneg (ha : 0 < α) (ha' : α < 1) : 0 ≤ factor α := by
  have := sub_pos.mpr ha'
  unfold factor
  positivity

/-- Integrability and a scale-invariant weighted estimate, also
valid on a single time step b=t. -/
theorem weighted_prefix (ha : 0 < α) (ha' : α < 1) (hb : 0 < b) (ht : b ≤ t)
    (hm : 0 ≤ M) (hv : ContinuousOn v (Ioc 0 b))
    (bound : ∀ s ∈ Ioc 0 b, |v s| ≤ M*s^(α-1)) :
    IntegrableOn (fun s => kernel α t s*v s) (Ioc 0 b) ∧
    |∫ s in Ioc 0 b, kernel α t s*v s| ≤ M * factor α * b^α * t^(-α) := by
  have hk := (integrable_kernel (t := t) (a := 0) (b := b) ha').1
  have hi := (((integrable_power ha b).integrable.const_mul (2^α * t^(-α))).add
    (hk.const_mul (2^(1-α) * b^(α-1)))).const_mul M
  have h : ∀ᵐ s ∂(volume.restrict (Ioc 0 b)), ‖kernel α t s*v s‖ ≤
      M*((2^α * t^(-α)) * s^(α-1) + (2^(1-α) * b^(α-1)) * kernel α t s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hk₀ : 0 ≤ kernel α t s := rpow_nonneg (sub_nonneg.mpr (hs.2.trans ht)) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk₀]
    refine (mul_le_mul_of_nonneg_left (bound s hs) hk₀).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (product_bound ha ha' hb ht hs) hm
  refine ⟨hi.mono' (hk.aestronglyMeasurable.mul
    (hv.aestronglyMeasurable measurableSet_Ioc)) h, ?_⟩
  have e := norm_integral_le_of_norm_le hi h
  simp only [Pi.add_apply] at e
  rw [Real.norm_eq_abs, integral_const_mul,
    integral_add ((integrable_power ha b).integrable.const_mul _) (hk.const_mul _),
    integral_const_mul, integral_const_mul, initial_mass ha hb] at e
  refine e.trans ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (prefix_mass ha ha' hb ht)
      (by positivity))) hm).trans_eq ?_)
  have hpow : b^(α-1)*b = b^α := by rw [← rpow_add_one hb.ne', sub_add_cancel]
  unfold factor
  linear_combination M * 2^(1-α) * t^(-α) / (1-α) * hpow

/-- First cell of the Caputo residual. Neither derivative nor
interpolation error is assumed bounded at time zero. -/
theorem first_error (ha : 0 < α) (ha' : α < 1) (hb : 0 < b) (ht : b ≤ t)
    (hm : 0 ≤ M) (hu : ContinuousOn u (Icc 0 b)) (hv : ContinuousOn v (Ioc 0 b))
    (hd : ∀ s ∈ Ioo 0 b, HasDerivAt u (v s) s)
    (bound : ∀ s ∈ Ioc 0 b, |v s| ≤ M*s^(α-1)) :
    |∫ s in Ioc 0 b, kernel α t s * (v s - average u 0 b)| ≤
      (M + M/α) * factor α * b^α * t^(-α) := by
  apply (weighted_prefix ha ha' hb ht (show 0 ≤ M+M/α by positivity)
    (hv.sub continuousOn_const) ?_).2
  intro s hs
  rw [add_mul]
  refine (abs_sub _ _).trans (add_le_add (bound _ hs) ?_)
  exact (initial_average ha hb hu hv hd bound).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos hs.1 hs.2 (sub_nonpos.mpr ha'.le)) (by positivity))

#print axioms initial_average
#print axioms weighted_prefix
#print axioms first_error

end NonLocalLib.Kernel.CaputoInitial
