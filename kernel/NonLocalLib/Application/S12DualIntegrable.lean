module

public import NonLocalLib.Application.S12DualScaling
public import NonLocalLib.Application.S12InterpolationSolutions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# S12 · Integrability and uniform estimates on physical cells
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set MeasureTheory Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

theorem phi_abs (r : ℝ) : |phi r| ≤ 10 := by
  unfold phi
  split
  next p =>
    have z : r ≤ 1 := by linarith only [p.2]
    have q := pow_le_pow_left₀ p.1 z 2
    have c := pow_le_pow_left₀ p.1 z 3
    rw [abs_le]
    constructor <;> linarith only [q,c,sq_nonneg r,pow_nonneg p.1 3]
  split
  next p =>
    have z : 1-r ≤ 1 := by linarith only [p.1]
    have w : 0 ≤ 1-r := sub_nonneg.mpr p.2
    have c := pow_le_pow_left₀ w z 3
    rw [abs_le]
    constructor <;> linarith only [c,pow_nonneg w 3]
  norm_num

theorem phi_measure (h : ℝ) (k : ℤ) : Measurable (fun x => factor h x k) := by
  have a : Continuous (fun x : ℝ => |x-(k:ℝ)*h|/(2*h)) := by fun_prop
  exact phi_measurable.comp a.measurable

theorem test_measure (h : ℝ) (k : ℤ) : Measurable (fun x => dualFactor h x k) := by
  apply (dual_cont.measurable.indicator measurableSet_Ioc).comp
  exact (measurable_id.div_const h).sub measurable_const

theorem tensor_integrable_1d {h : ℝ} (hh : 0 < h) (k : ℤ) :
    Integrable (fun x => factor h x k * factor h x k) ∧
    (∫ x, factor h x k * factor h x k) ≤ 400*h := by
  let I := Icc ((k:ℝ)*h-2*h) ((k:ℝ)*h+2*h)
  let g := I.indicator (fun _ => (100:ℝ))
  have ig : Integrable g := (integrable_indicator_iff measurableSet_Icc).mpr
    (continuous_const.continuousOn.integrableOn_Icc)
  have hbound (x : ℝ) : ‖factor h x k * factor h x k‖ ≤ g x := by
    by_cases e : x ∈ I
    · rw [show g x = 100 from indicator_of_mem e _,norm_mul,Real.norm_eq_abs]
      exact (mul_self_le_mul_self (abs_nonneg _) (phi_abs _)).trans (by norm_num)
    have p : 1 ≤ |x-(k:ℝ)*h|/(2*h) := by
      rw [le_div_iff₀ (by positivity : 0 < 2*h)]
      by_contra! t
      apply e
      constructor <;> linarith only [t,le_abs_self (x-(k:ℝ)*h),neg_le_abs (x-(k:ℝ)*h)]
    rw [show g x = 0 from indicator_of_notMem e _,factor,phi_edge p,zero_mul,norm_zero]
  have i : Integrable (fun x => factor h x k * factor h x k) :=
    ig.mono' ((phi_measure h k).mul (phi_measure h k)).aestronglyMeasurable
      (ae_of_all _ hbound)
  refine ⟨i,(integral_mono i ig (fun x => (le_abs_self _).trans (hbound x))).trans ?_⟩
  unfold g I
  rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,smul_eq_mul,
    show (k:ℝ)*h+2*h-((k:ℝ)*h-2*h) = 4*h by ring,max_eq_left (by positivity)]
  apply le_of_eq
  ring

theorem test_integrable_1d {h : ℝ} (hh : 0 < h) (k : ℤ) :
    Integrable (fun x => dualFactor h x k * dualFactor h x k) := by
  by_contra p
  have z := pair_dual hh k k
  rw [integral_undef p,ite_eq_left rfl] at z
  exact (by positivity : 0 < 576*h).ne z

theorem cross_integrable {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    (i : Integrable (fun x => f x * f x)) (j : Integrable (fun x => g x * g x)) :
    Integrable (fun x => f x * g x) := by
  apply (i.add j).mono' (mf.mul mg).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖f x * g x‖ ≤ f x * f x + g x * g x
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith only [sq_nonneg (f x - g x),sq_nonneg (f x + g x)]

end NonLocalLib.Application.S12.Interpolation
