module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Integrated first and second translation differences

Use the fundamental theorem along the translated segment before integrating
over the base point. This retains spatial integrability at every increment.
-/

@[expose] public section
noncomputable section

open Function MeasureTheory Set

namespace NonLocalLib.Kernel.Increment

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F]

/-- Translation by z minus the identity. -/
def diff (f : E → F) (z x : E) : F := f (x + z) - f x

/-- Positive second difference, equal to 2f(x) − f(x+z) − f(x−z). -/
def second (f : E → F) (z : E) : E → F := diff (diff f z) (-z)

variable {f : E → F}

theorem integrable_diff (hf : Integrable f) (z : E) : Integrable (diff f z) :=
  ((measurePreserving_add_right volume z).integrable_comp_of_integrable hf).sub hf

theorem integrable_second (hf : Integrable f) (z : E) : Integrable (second f z) :=
  integrable_diff (integrable_diff hf z) (-z)

theorem diff_bound (hf : Integrable f) (z : E) :
    ∫ x, ‖diff f z x‖ ≤ 2 * ∫ x, ‖f x‖ := by
  have hi : Integrable (fun x => ‖f (x + z)‖) :=
    ((measurePreserving_add_right volume z).integrable_comp_of_integrable hf).norm
  refine (integral_mono (integrable_diff hf z).norm (hi.add hf.norm)
    (fun x => norm_sub_le (f (x+z)) (f x))).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hf.norm, integral_add_right_eq_self (fun x => ‖f x‖), two_mul]

theorem second_bound (hf : Integrable f) (z : E) :
    ∫ x, ‖second f z x‖ ≤ 4 * ∫ x, ‖f x‖ := by
  exact (diff_bound (integrable_diff hf z) (-z)).trans
    ((mul_le_mul_of_nonneg_left (diff_bound hf z) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

variable [NormedSpace ℝ F] [CompleteSpace F]
    {df : E → E →L[ℝ] F} {ddf : E → E →L[ℝ] E →L[ℝ] F}

/-- The integral over all base points costs one derivative and one power of the
step. No finite measure assumption on the base space is used. -/
theorem first_order (hf : Integrable f) (h : ∀ x, HasFDerivAt f (df x) x)
    (hc : Continuous df) (hi : Integrable (fun x => ‖df x‖)) (z : E) :
    ∫ x, ‖diff f z x‖ ≤ (∫ x, ‖df x‖) * ‖z‖ := by
  let g (t : ℝ) (x : E) := ‖df (x + t • z)‖
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  have hj : Integrable (uncurry g) (ν.prod volume) := by
    rw [integrable_prod_iff (by unfold g uncurry; fun_prop)]
    constructor
    · filter_upwards with t
      exact (measurePreserving_add_right volume (t • z)).integrable_comp_of_integrable hi
    · simp only [uncurry_apply_pair, g, Real.norm_of_nonneg (norm_nonneg _)]
      simp_rw [integral_add_right_eq_self (fun x => ‖df x‖)]
      exact integrable_const _
  have he (x : E) : ‖diff f z x‖ ≤ (∫ t, g t x ∂ν) * ‖z‖ := by
    let p := fun t : ℝ => x + t • z
    let v := fun t : ℝ => df (p t) z
    have hd (t : ℝ) : HasDerivAt (f ∘ p) (v t) t := by
      have hp : HasDerivAt p z t := by
        simpa [p] using ((hasDerivAt_id' t).smul_const z).const_add x
      exact (h (p t)).comp_hasDerivAt t hp
    have hv : Continuous v := by unfold v p; fun_prop
    have hi' := hv.intervalIntegrable (μ := volume) 0 1
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi'
    rw [intervalIntegral.integral_of_le zero_le_one] at ht
    have hx : diff f z x = ∫ t, v t ∂ν := by
      simpa [diff, p, ν] using ht.symm
    rw [hx, ← integral_mul_const]
    have hg : Integrable (fun t => g t x) ν :=
      ((show Continuous (fun t => g t x) by unfold g; fun_prop).intervalIntegrable
        (μ := volume) 0 1).1
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hi'.1.norm (hg.mul_const _) (fun t => (df (p t)).le_opNorm z))
  refine (integral_mono (integrable_diff hf z).norm (hj.integral_prod_right.mul_const _) he).trans_eq ?_
  simp only [uncurry_apply_pair]
  rw [integral_mul_const, ← integral_integral_swap hj]
  simp only [g, integral_add_right_eq_self (fun x => ‖df x‖)]
  simp [ν]

/-- The integrated second difference gains two powers of the increment. -/
theorem second_order (hf : Integrable f) (h : ∀ x, HasFDerivAt f (df x) x)
    (hc : Continuous df) (hi : Integrable df) (h' : ∀ x, HasFDerivAt df (ddf x) x)
    (hc' : Continuous ddf) (hi' : Integrable (fun x => ‖ddf x‖)) (z : E) :
    ∫ x, ‖second f z x‖ ≤ (∫ x, ‖ddf x‖) * ‖z‖ ^ 2 := by
  have hd (x : E) : HasFDerivAt (diff f z) (diff df z x) x := by
    have ha : HasFDerivAt (fun y => f (y + z)) (df (x + z)) x := by
      simpa [Function.comp_def] using
        (h (x + z)).comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const z)
    exact ha.sub (h x)
  have hcd : Continuous (diff df z) := by unfold diff; fun_prop
  refine (first_order (integrable_diff hf z) hd hcd (integrable_diff hi z).norm (-z)).trans ?_
  rw [norm_neg, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (first_order hi h' hc' hi' z) (norm_nonneg _)

end NonLocalLib.Kernel.Increment
