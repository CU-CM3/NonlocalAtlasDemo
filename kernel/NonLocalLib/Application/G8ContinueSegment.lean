module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An elementary ball inequality for G8

For two points in a ball we integrate the directional derivative up to
their midpoint. Each of the two maps has Jacobian at least 2⁻ᵈ.
Only ordinary, unweighted smooth approximation is used below.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}

theorem square_bound {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (h : Integrable f ν) (hs : Integrable (fun x => f x ^ 2) ν) :
    (∫ x, f x ∂ν) ^ 2 ≤ ν.real univ * ∫ x, f x ^ 2 ∂ν := by
  let M := ν.real univ
  let A := ∫ x, f x ∂ν
  have hm : 0 ≤ M := measureReal_nonneg
  rcases hm.eq_or_lt with he|hp
  · have h0 : ν = 0 := Measure.measure_univ_eq_zero.mp
      ((ENNReal.toReal_eq_zero_iff _).mp he.symm |>.resolve_right (measure_ne_top _ _))
    simp [h0]
  have ht := integral_nonneg (μ := ν) (fun x => sq_nonneg (M * f x - A))
  simp_rw [show ∀ x, (M * f x - A) ^ 2 = M^2 * (f x)^2 - (2*M*A)*f x + A^2 by intro; ring] at ht
  rw [integral_add (f := fun x => M^2 * (f x)^2 - (2*M*A)*f x) ((hs.const_mul _).sub (h.const_mul _)) (integrable_const (A^2)),
      integral_sub (hs.const_mul (M^2)) (h.const_mul (2*M*A)), integral_const_mul,
      integral_const_mul, integral_const,smul_eq_mul] at ht
  change 0 ≤ M^2 * (∫ x, f x ^ 2 ∂ν) - 2*M*A*A + M*A^2 at ht
  change A^2 ≤ M * ∫ x, f x ^ 2 ∂ν
  apply le_of_mul_le_mul_left _ hp
  linarith

omit [BorelSpace E] in
theorem finite (μ : Measure E) [μ.IsAddHaarMeasure] (z : E) (r : ℝ) :
    IsFiniteMeasure (μ.restrict (ball z r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

omit [BorelSpace E] in
theorem pos (μ : Measure E) [μ.IsAddHaarMeasure] (z : E) (hr : 0 < r) :
    0 < μ.real (ball z r) :=
  ENNReal.toReal_pos (measure_ball_pos μ z hr).ne' measure_ball_lt_top.ne

theorem integrable {f : E → ℝ} (hf : Continuous f) :
    IntegrableOn f (ball z r) μ :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
    ball_subset_closedBall

theorem affine_upper {f : E → ℝ} {a : ℝ} {v : E} {S T : Set E}
    (ha : 0 < a) (hT : MeasurableSet T)
    (hmap : MapsTo (fun x => a • x + v) S T) (hi : IntegrableOn f T μ)
    (hp : ∀ y ∈ T, 0 ≤ f y) (hS : MeasurableSet S) :
    (∫ x in S, f (a • x + v) ∂μ) ≤ (a ^ finrank ℝ E)⁻¹ * ∫ y in T, f y ∂μ := by
  let F := T.indicator f
  have hF : Integrable F μ := (integrable_indicator_iff hT).mpr hi
  have hG : Integrable (fun x => F (a • x + v)) μ :=
    (hF.comp_add_right v).comp_smul ha.ne'
  calc
    _ = ∫ x in S, F (a • x + v) ∂μ := setIntegral_congr_fun hS fun x hx =>
      (indicator_of_mem (hmap hx) f).symm
    _ ≤ ∫ x, F (a • x + v) ∂μ := setIntegral_le_integral hG
      (Eventually.of_forall fun x => indicator_nonneg hp _)
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg μ (fun y => F (y + v)) a (hR := ha.le),
        integral_add_right_eq_self F,smul_eq_mul]
      unfold F
      rw [integral_indicator hT]

def path (x y : E) (t : ℝ) := (1-t) • x + t • y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem segment {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x y : E) {a b : ℝ} (hab : a ≤ b) :
    (f (path x y b) - f (path x y a))^2 ≤ (b-a) * ‖y-x‖^2 *
      ∫ t in Ioc a b, ‖fderiv ℝ f (path x y t)‖^2 := by
  let g := fun t : ℝ => fderiv ℝ f (path x y t) (y-x)
  have hc : Continuous (fun t => fderiv ℝ f (path x y t)) :=
    (hf.continuous_fderiv one_ne_zero).comp (by unfold path; fun_prop)
  have hg : Continuous g := hc.clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun t => f (path x y t)) (g t) t := by
    have hh : HasDerivAt (path x y) (y-x) t := by
      have hp := (((hasDerivAt_id' t).const_sub (1:ℝ)).smul_const x).add
        ((hasDerivAt_id' t).smul_const y)
      rw [neg_smul, one_smul,one_smul,add_comm (-x),← sub_eq_add_neg] at hp
      exact hp
    exact (((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hh)
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => f (path x y t)) (f' := g) (fun t _ => hd t)
    (hg.intervalIntegrable a b)
  rw [← hfund, intervalIntegral.integral_of_le hab]
  have h := square_bound (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hg.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ν := volume.restrict (Ioc a b))
  rw [Measure.real, Measure.restrict_apply_univ,← Measure.real,
    Real.volume_real_Ioc_of_le hab] at h
  refine h.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab)
  rw [← integral_const_mul]
  apply integral_mono ((hg.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (((hc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
  intro t
  have hm := (fderiv ℝ f (path x y t)).le_opNorm (y-x)
  calc
    g t ^ 2 = ‖g t‖ ^ 2 := by rw [Real.norm_eq_abs,sq_abs]
    _ ≤ (‖fderiv ℝ f (path x y t)‖ * ‖y-x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hm _
    _ = _ := by rw [mul_pow,mul_comm]; rfl

end NonLocalLib.Application.G8.Balls
