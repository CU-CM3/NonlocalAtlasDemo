module

public import NonLocalLib.Application.G8ContinueMidpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Poincaré inequality on a ball, including limits in the ordinary Sobolev norm
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}

theorem spring {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in ball z r, ∫ y in ball z r, (f x - f y)^2 ∂μ ∂μ) ≤
      4 * μ.real (ball z r) * cost μ z r f := by
  let := finite μ z r
  have hc := hf.continuous
  have hu := ball_product (F := jump f) (μ := μ) (z := z) (r := r)
    (by unfold Function.uncurry jump path; fun_prop)
  have hv := ball_product (F := fun x y => (f x - f y)^2) (μ := μ) (z := z) (r := r)
    (by unfold Function.uncurry; fun_prop)
  have h := integrate_bound (F := fun y => ∫ x in ball z r, jump f x y ∂μ)
    measurableSet_ball hu.integral_prod_right (fun _ hy => half_bound hf hy)
  calc
    _ ≤ ∫ x in ball z r, 2 * (∫ y in ball z r, jump f x y ∂μ) +
        2 * (∫ y in ball z r, jump f y x ∂μ) ∂μ := by
      apply integral_mono hv.integral_prod_left
        ((hu.integral_prod_left.const_mul _).add (hu.integral_prod_right.const_mul _))
      intro x
      change (∫ y in ball z r, (f x - f y)^2 ∂μ) ≤
        2 * (∫ y in ball z r, jump f x y ∂μ) + 2 * (∫ y in ball z r, jump f y x ∂μ)
      have cx : Continuous (fun y => jump f x y) := by unfold jump path; fun_prop
      have cy : Continuous (fun y => jump f y x) := by unfold jump path; fun_prop
      have cz : Continuous (fun y => (f x - f y)^2) := by fun_prop
      rw [← integral_const_mul,← integral_const_mul,← integral_add
        ((integrable cx).const_mul _) ((integrable cy).const_mul _)]
      apply integral_mono (integrable cz)
        (((integrable cx).const_mul _).add ((integrable cy).const_mul _))
      intro y
      change (f x - f y)^2 ≤ 2 * jump f x y + 2 * jump f y x
      have e : path y x (1/2) = path x y (1/2) := by
        unfold path
        rw [show (1:ℝ)-1/2=1/2 by norm_num,add_comm]
      unfold jump
      rw [e]
      linarith [sq_nonneg (2*f (path x y (1/2)) - f x - f y)]
    _ ≤ _ := by
      rw [integral_add (f := fun x => 2 * ∫ y in ball z r, jump f x y ∂μ)
          (g := fun y => 2 * ∫ x in ball z r, jump f x y ∂μ)
          (hu.integral_prod_left.const_mul _) (hu.integral_prod_right.const_mul _),
        integral_const_mul,integral_const_mul,integral_integral_swap hu]
      linarith

def mean (μ : Measure E) (z : E) (r : ℝ) (u : E → ℝ) :=
  (∫ x in ball z r, u x ∂μ) / μ.real (ball z r)

omit [BorelSpace E] in
theorem square_mean {u : E → ℝ} (hu : MemLp u 2 (μ.restrict (ball z r))) (hr : 0 < r) :
    μ.real (ball z r) * mean μ z r u ^ 2 ≤ ∫ x in ball z r, u x ^ 2 ∂μ := by
  let := finite μ z r
  have h := square_bound (hu.integrable (by norm_num)) hu.integrable_sq
  rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real] at h
  have hp := pos μ z hr
  unfold mean
  field_simp
  exact h

theorem mp {u : E → ℝ} (hu : Continuous u) : MemLp u 2 (μ.restrict (ball z r)) :=
  (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr (integrable (hu.pow 2))

omit [BorelSpace E] in
theorem shift {u : E → ℝ} {c : ℝ} (hu : IntegrableOn u (ball z r) μ) (hr : 0 < r) :
    mean μ z r (fun x => u x - c) = mean μ z r u - c := by
  let := finite μ z r
  have hp := pos μ z hr
  unfold mean
  rw [integral_sub hu (integrable_const c),setIntegral_const, smul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ hp.ne']

theorem smooth {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hr : 0 < r) :
    (∫ x in ball z r, (f x - mean μ z r f)^2 ∂μ) ≤ 4 * cost μ z r f := by
  let := finite μ z r
  have hc := hf.continuous
  have hv := ball_product (F := fun x y => (f x - f y)^2) (μ := μ) (z := z) (r := r)
    (by unfold Function.uncurry; fun_prop)
  have hp := pos μ z hr
  apply le_of_mul_le_mul_left _ hp
  rw [← integral_const_mul, mul_left_comm,← mul_assoc]
  refine LE.le.trans ?_ (spring hf)
  have ct : Continuous (fun x => (f x - mean μ z r f)^2) := by fun_prop
  apply integral_mono ((integrable ct).const_mul _) hv.integral_prod_left
  intro x
  have h := square_mean (μ := μ) (z := z)
    (mp (show Continuous (fun y => f y - f x) by fun_prop)) hr
  rw [shift (integrable hc) hr,sub_sq_comm] at h
  simpa only [Function.uncurry, sub_sq_comm (f x)] using h

end NonLocalLib.Application.G8.Balls
