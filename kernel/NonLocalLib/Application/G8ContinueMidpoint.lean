module

public import NonLocalLib.Application.G8ContinueSegment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging over half-segments inside a ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}

theorem on_product {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y] [T2Space X] [T2Space Y]
    {m : Measure X} {n : Measure Y} [SFinite m] [SFinite n]
    [IsFiniteMeasureOnCompacts m] [IsFiniteMeasureOnCompacts n]
    {s S : Set X} {t T : Set Y} (hs : s ⊆ S) (ht : t ⊆ T)
    (hS : IsCompact S) (hT : IsCompact T)
    {F : X → Y → ℝ} (hf : Continuous (Function.uncurry F)) :
    Integrable (Function.uncurry F) ((m.restrict s).prod (n.restrict t)) := by
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (hS.prod hT)).mono_set (prod_mono hs ht)

theorem ball_product {F : E → E → ℝ} (hf : Continuous (Function.uncurry F)) :
    Integrable (Function.uncurry F) ((μ.restrict (ball z r)).prod (μ.restrict (ball z r))) :=
  on_product ball_subset_closedBall ball_subset_closedBall
    (isCompact_closedBall z r) (isCompact_closedBall z r) hf

theorem on_strip {F : E → ℝ → ℝ} {a b : ℝ} (hf : Continuous (Function.uncurry F)) :
    Integrable (Function.uncurry F)
      ((μ.restrict (ball z r)).prod (volume.restrict (Ioc a b))) :=
  on_product ball_subset_closedBall Ioc_subset_Icc_self
    (isCompact_closedBall z r) isCompact_Icc hf

theorem integrate_bound {X : Type*} [MeasurableSpace X] {m : Measure X}
    {s : Set X} (hs : MeasurableSet s) [IsFiniteMeasure (m.restrict s)]
    {F : X → ℝ} {A : ℝ} (hi : IntegrableOn F s m) (h : ∀ x ∈ s, F x ≤ A) :
    ∫ x in s, F x ∂m ≤ m.real s * A := by
  simpa only [setIntegral_const, smul_eq_mul] using
    (setIntegral_mono_on hi (integrable_const A) hs h)

def jump (f : E → ℝ) (x y : E) := (f (path x y (1/2)) - f x)^2
def cost (μ : Measure E) (z : E) (r : ℝ) (f : E → ℝ) :=
  2 ^ finrank ℝ E * r^2 * ∫ x in ball z r, ‖fderiv ℝ f x‖^2 ∂μ

theorem half_bound {f : E → ℝ} (hf : ContDiff ℝ 1 f) {y : E} (hy : y ∈ ball z r) :
    ∫ x in ball z r, jump f x y ∂μ ≤ cost μ z r f := by
  let F := fun x : E => ‖fderiv ℝ f x‖^2
  have hc : Continuous F := (hf.continuous_fderiv one_ne_zero).norm.pow 2
  have hh := on_strip (μ := μ) (z := z) (r := r) (a := 0) (b := 1/2)
    (F := fun x t => F (path x y t)) (hc.comp (by unfold path; fun_prop))
  have bound (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (1/2)) :
      (∫ x in ball z r, F (path x y t) ∂μ) ≤
        2 ^ finrank ℝ E * ∫ x in ball z r, F x ∂μ := by
    have hq : 1/2 ≤ 1-t := by linarith [ht.2]
    have hp : 0 < 1-t := by linarith
    refine (affine_upper hp measurableSet_ball
      (fun x hx => convex_ball z r hx hy hp.le ht.1.le (by ring))
      (integrable hc) (fun _ _ => sq_nonneg _) measurableSet_ball).trans ?_
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hp (by norm_num)).mpr (by linarith)) _
  have hu := integrate_bound (F := fun t => ∫ x in ball z r, F (path x y t) ∂μ) measurableSet_Ioc hh.integral_prod_right bound
  rw [← integral_integral_swap hh,Real.volume_real_Ioc_of_le (by norm_num)] at hu
  have cj : Continuous (fun x => jump f x y) := by
    have := hf.continuous
    unfold jump path
    fun_prop
  calc
    _ ≤ ∫ x in ball z r, 2 * r^2 * (∫ t in Ioc (0:ℝ) (1/2), F (path x y t)) ∂μ := by
      apply setIntegral_mono_on (integrable cj)
        (hh.integral_prod_left.const_mul _) measurableSet_ball
      intro x hx
      have he := segment hf x y (show (0:ℝ) ≤ 1/2 by norm_num)
      rw [show path x y 0 = x by simp [path]] at he
      refine he.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _))
      have hd : ‖y-x‖ ≤ 2*r := by
        rw [← dist_eq_norm]
        linarith [mem_ball.mp hx, mem_ball.mp hy, dist_triangle_right y x z]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hd 2]
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*r^2 by positivity)).trans_eq
        (by unfold cost F; ring)

end NonLocalLib.Application.G8.Balls
