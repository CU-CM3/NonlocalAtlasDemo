module

public import NonLocalLib.Application.H6Memory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-!
# H6 · the Laplace symbol of the general Lévy memory kernel
-/

namespace NonLocalLib.Application.H6Tail
open MeasureTheory Set Real Filter Topology NonLocalLib.Application.H6Subordinator NonLocalLib.Application.H6Laplace
open NonLocalLib.Application.H6Discount
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ → ℝ}
    {φ : ℝ → ℝ} {κ : ℝ} {μ : Measure ℝ} {a t : ℝ}

def w (μ : Measure ℝ) (t : ℝ) := if 0 < t then (μ (Ioi t)).toReal else 0

theorem support (μ : Measure ℝ) (t : ℝ) (ht : t ≤ 0) : w μ t = 0 :=
  ite_eq_right ht.not_gt

theorem measurable_w (μ : Measure ℝ) : Measurable (w μ) := by
  have hm : Antitone (fun t : ℝ => μ (Ioi t)) :=
    fun _ _ h => measure_mono (Ioi_subset_Ioi h)
  exact Measurable.ite measurableSet_Ioi hm.measurable.ennreal_toReal measurable_const

theorem nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ w μ t := by
  unfold w
  split
  · exact ENNReal.toReal_nonneg
  exact le_rfl

theorem finite (h : Process P U φ κ μ) (ht : 0 < t) : μ (Ioi t) ≠ ∞ := by
  let F (r : ℝ) := ENNReal.ofReal (1 - exp (-1*r))
  have hp : 0 < F t := ENNReal.ofReal_pos.mpr
    (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
  have hi : F t * μ (Ioi t) ≤ ENNReal.ofReal (φ 1) := by
    rw [h.exponent 1 zero_lt_one, ← setLIntegral_const]
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (lintegral_mono_set (f := F) (Ioi_subset_Ioi ht.le))
    refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt hr) (by norm_num : (-1:ℝ) ≤ 0))) _)
  intro he
  rw [he, ENNReal.mul_top hp.ne'] at hi
  exact ENNReal.ofReal_ne_top (top_unique hi)

private theorem slice (ha : 0 < a) (ht : 0 < t) :
    (∫⁻ r in Ioo 0 t, discount a r) =
      ENNReal.ofReal (1/a) * ENNReal.ofReal (1 - exp (-a*t)) := by
  have hi := integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  unfold discount
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioo_subset_Ioi_self)
    (Eventually.of_forall fun _ => (exp_pos _).le),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    ← intervalIntegral.integral_Ioi_sub_Ioi hi ht.le, integral_exp_mul_Ioi (neg_neg_of_pos ha),
    integral_exp_mul_Ioi (neg_neg_of_pos ha), ← ENNReal.ofReal_mul (by positivity)]
  rw [mul_zero,exp_zero]
  congr 1
  ring

variable [SFinite μ]

theorem tonelli (ha : 0 < a) (μ : Measure ℝ) [SFinite μ] :
    (∫⁻ r in Ioi (0:ℝ), discount a r * μ (Ioi r)) =
      ENNReal.ofReal (1/a) * ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (1-exp (-a*t)) ∂μ := by
  let F (r t : ℝ) := (Ioi r).indicator (fun _ => discount a r) t
  have hm : Measurable (Function.uncurry F) :=
    ((md a).comp measurable_fst).indicator (measurableSet_lt measurable_fst measurable_snd)
  have he (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) : discount a r * μ (Ioi r) =
      ∫⁻ t in Ioi (0:ℝ), F r t ∂μ := by
    unfold F
    rw [lintegral_indicator_const measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (le_of_lt hr))]
  refine (setLIntegral_congr_fun measurableSet_Ioi he).trans ?_
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h (r : ℝ) : F r t = (Iio t).indicator (discount a) r := by
    simp [F, indicator]
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi]
  exact slice ha ht

theorem identity (h : Process P U φ κ μ) (ha : 0 < a) :
    ENNReal.ofReal κ + (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (weighted a (w μ) t)) =
      ENNReal.ofReal (φ a) * ENNReal.ofReal (1/a) := by
  have he (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      ENNReal.ofReal (weighted a (w μ) t) = discount a t * μ (Ioi t) := by
    rw [weighted,w,ite_eq_left (show 0 < t from ht),smul_eq_mul,
      ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_toReal (finite h ht)]
    rfl
  rw [setLIntegral_congr_fun measurableSet_Ioi he,tonelli ha,h.exponent _ ha,
    add_mul,← ENNReal.ofReal_mul (mul_nonneg h.drift ha.le),
    show κ*a*(1/a) = κ by field_simp,mul_comm (ENNReal.ofReal (1/a))]

theorem good (h : Process P U φ κ μ) : Good (w μ) := by
  intro a ha
  have hm : Measurable (weighted a (w μ)) := by
    have h := measurable_w μ
    unfold weighted
    fun_prop
  have hi := identity h ha
  refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Eventually.of_forall fun t => mul_nonneg (exp_pos _).le (nonneg _ _))).mp ?_
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (le_add_self.trans_eq hi)

theorem symbol [IsProbabilityMeasure P] (h : Process P U φ κ μ) (ha : 0 < a) :
    κ + lap a (w μ) = φ a / a := by
  obtain ⟨S,hS,_⟩ := h.regularize
  have hi := identity h ha
  rw [← ofReal_integral_eq_lintegral_ofReal (good h _ ha)
    (Eventually.of_forall fun t => mul_nonneg (exp_pos _).le (nonneg _ _))] at hi
  have H := congrArg ENNReal.toReal hi
  have hn : 0 ≤ lap a (w μ) := integral_nonneg (fun _ => mul_nonneg (exp_pos _).le (nonneg _ _))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h.drift, ← lap, ENNReal.toReal_ofReal hn, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hS.pos ha).le, ENNReal.toReal_ofReal (by positivity),mul_one_div] at H
  exact H

#print axioms symbol

end NonLocalLib.Application.H6Tail
