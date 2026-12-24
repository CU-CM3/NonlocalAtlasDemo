module

public import NonLocalLib.Kernel.OrderGap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-!
# Sign tests against time derivatives

Positive-part contraction from smooth tests of an ordered pressure
difference. The derivative may have either sign even where the pressure
difference is positive. The scalar fundamental theorem is applied along
absolutely continuous time representatives for almost every space point.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.StrongGap
open MeasureTheory Set Filter Topology SignTest

variable {a b : ℝ}

/-- Integrated chain rule at the corner of the positive part. -/
theorem increase {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : AbsolutelyContinuousOnInterval f a b) :
    (∫ t in Ioc a b, if 0 < f t then deriv f t else 0) =
      max (f b) 0 - max (f a) 0 := by
  let g := fun t => max (f t) 0
  have hg : AbsolutelyContinuousOnInterval g a b :=
    Lp.lipschitzWith_pos_part.comp_absolutelyContinuousOnInterval hc
  have key := hg.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab] at key
  refine Eq.trans ?_ key
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hc.ae_differentiableAt,
    ae_restrict_mem measurableSet_Ioc] with t ht mem
  have cont := (ht (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self mem)).continuousAt
  by_cases h : 0 < f t
  · have he : g =ᶠ[𝓝 t] f := by
      filter_upwards [cont.eventually (lt_mem_nhds h)] with s hs
      exact max_eq_left (le_of_lt hs)
    simpa only [ite_eq_left h] using he.deriv_eq.symm
  · have hmin : IsLocalMin g t := by
      refine Eventually.of_forall fun s => ?_
      change max (f t) 0 ≤ max (f s) 0
      rw [max_eq_right (le_of_not_gt h)]
      exact le_max_right _ _
    simpa only [ite_eq_right h] using hmin.deriv_eq_zero.symm

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d w : X → ℝ}

/-- The sign limit with a multiplier d independent of the sign of w. -/
theorem tested (hd : Integrable d μ) (hw : Measurable w)
    (weak : ∀ n, (∫ x, d x * smooth n (w x) ∂μ) ≤ 0) :
    (∫ x, if 0 < w x then d x else 0 ∂μ) ≤ 0 := by
  refine le_of_tendsto (f := fun n => ∫ x, d x * smooth n (w x) ∂μ)
    (show Tendsto _ atTop _ from ?_) (Eventually.of_forall weak)
  refine tendsto_integral_of_dominated_convergence (fun x => |d x|)
    (fun n => hd.aestronglyMeasurable.mul
      ((SignTest.continuous n).comp_aestronglyMeasurable hw.aestronglyMeasurable))
    hd.abs (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (unit n _)
  · apply tendsto_const_nhds.congr'
    by_cases h : 0 < w x
    · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (1 / w x))] with n hn
      simp only [smooth, Real.smoothTransition.one_of_one_le ((div_le_iff₀ h).mp hn),
        ite_eq_left h, mul_one]
    · filter_upwards with n
      simp only [smooth, Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (le_of_not_gt h)), ite_eq_right h, mul_zero]

def changeRate (f : X → ℝ → ℝ) (z : X × ℝ) := deriv (f z.1) z.2

abbrev slab (μ : Measure X) (a b : ℝ) := μ.prod (volume.restrict (Ioc a b))

/-- Fubini, smooth sign approximation and the fundamental theorem
give an endpoint inequality. Absolute continuity and integrability
refer to the difference f. No smoothness of w is needed. -/
theorem endpoints [SFinite μ] {f : X → ℝ → ℝ} {p : X × ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (f x) a b)
    (ha : Integrable (fun x => f x a) μ) (hb : Integrable (fun x => f x b) μ)
    (hd : Integrable (changeRate f) (slab μ a b))
    (hp : Measurable p)
    (order : ∀ z, 0 < p z ↔ 0 < f z.1 z.2)
    (weak : ∀ n, (∫ z, changeRate f z * smooth n (p z) ∂slab μ a b) ≤ 0) :
    plus μ (fun x => f x b) ≤ plus μ (fun x => f x a) := by
  have hi : Integrable (fun z => if 0 < p z then changeRate f z else 0) (slab μ a b) := by
    refine (hd.indicator (measurableSet_lt (measurable_const (a := (0:ℝ))) hp)).congr ?_
    exact Eventually.of_forall fun z => by simp [Set.indicator_apply]
  have h := tested hd hp weak
  rw [integral_prod _ hi] at h
  rw [← sub_nonpos, plus, plus, ← integral_sub (integrable_plus hb) (integrable_plus ha)]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [hf] with x hx
  simpa only [order,changeRate] using (increase hab hx).symm

end NonLocalLib.Kernel.StrongGap
