module

public import NonLocalLib.Application.S15GreenDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# S15 · The absolutely continuous Green tail

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), pp. 618–620.
https://doi.org/10.1093/imanum/dry011

After the initial point mass, the convolution coefficients sum
absolutely in L¹ as well as in the continuous dual. This identifies
the nonsingular part of the Green distribution.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Periodic
open MeasureTheory Set Filter Topology

open UnitAddTorus
open scoped ENNReal

local instance cellHaarDensity : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

namespace Kernel

variable (k : Kernel d)

def walk : ℕ → Cell d → ℝ
  | 0 => k.normalized
  | n+1 => mix k.normalized (walk n)

lemma walk_integrable (n : ℕ) : Integrable (k.walk n) (law d) := by
  induction n with
  | zero => exact k.normal_integrable
  | succ n ih =>
    exact k.normal_integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) ih

lemma walk_average (n : ℕ) (f : Field d) (y : Cell d) :
    mix (k.walk n) f y = k.iterate (n+1) f y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [walk, mix_assoc k.normal_integrable (k.walk_integrable n)]
    have h : mix (k.walk n) f = ⇑(k.iterate (n+1) f) := funext ih
    rw [h]
    rfl

def residual (n : ℕ) (t : Cell d) : ℝ := k.mass⁻¹ * (k.walk n t - 1)

lemma residual_integrable (n : ℕ) : Integrable (k.residual n) (law d) :=
  ((k.walk_integrable n).sub (integrable_const 1)).const_mul _

lemma residual_average (n : ℕ) (f : Field d) (y : Cell d) :
    (∫ t, k.residual n t * reflect y f t ∂law d) = k.term (n+1) f y := by
  have h : Integrable (fun t => f (y-t)) (law d) := field_integrable (reflect y f)
  simp only [residual, reflect_apply, mul_assoc, sub_mul, one_mul]
  rw [integral_const_mul, integral_sub (mix_integrable (k.walk_integrable n) f.continuous y)
    h, integral_sub_left_eq_self]
  rw [← mix_apply, walk_average, term_apply, center_apply, map_sub,
    iterate_constant, smul_apply, smul_eq_mul, sub_apply, constant_apply]
  rfl

def tailTerm (n : ℕ) : LOne d := (k.residual_integrable n).toL1 (k.residual n)

lemma tailTerm_bound (n : ℕ) : ‖k.tailTerm n‖ ≤ ‖k.term (n+1)‖ := by
  unfold tailTerm
  rw [L1.norm_of_fun_eq_integral_norm]
  refine detect_norm (k.residual_integrable n) ?_
  intro f hf
  have h := k.residual_average n (reflect 0 f) 0
  rw [reflect_reflect] at h
  rw [h]
  refine (le_abs_self _).trans (((k.term (n+1) (reflect 0 f)).norm_coe_le_norm 0).trans ?_)
  exact ((k.term (n+1)).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg (k.term (n+1))) ((reflect_bound 0 f).trans hf))

lemma tailTerm_apply (n : ℕ) (y : Cell d) (f : Field d) :
    test (reflect y f) (k.tailTerm n) = k.coefficient y (n+1) f := by
  rw [test_apply]
  refine Eq.trans ?_ (k.residual_average n f y)
  refine integral_congr_ae ?_
  filter_upwards [(k.residual_integrable n).coeFn_toL1] with t ht
  rw [tailTerm, ht]

lemma tail_absolute : Summable (fun n => ‖k.tailTerm n‖) := by
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg (k.tailTerm n)) k.tailTerm_bound
    ((summable_nat_add_iff 1).mpr k.absolute)

def tailDensity : LOne d := ∑' n, k.tailTerm n

lemma tail_sum : HasSum k.tailTerm k.tailDensity := k.tail_absolute.of_norm.hasSum

lemma tail_test (y : Cell d) (f : Field d) :
    HasSum (fun n => k.coefficient y (n+1) f)
      (∫ t, k.tailDensity t * f (y-t) ∂law d) := by
  have h := k.tail_sum.mapL (test (reflect y f))
  simp only [tailTerm_apply] at h
  exact h

def regular (y : Cell d) (x : Cell d) : ℝ := k.tailDensity (y-x) - k.mass⁻¹

lemma regular_integrable (y : Cell d) : Integrable (k.regular y) (law d) :=
  ((Measure.measurePreserving_sub_left (law d) y).integrable_comp_of_integrable
    (L1.integrable_coeFn k.tailDensity)).sub (integrable_const _)

/-- The singular term has precisely mass 1/C. The remaining density
is integrable, even when the jump density is unbounded. -/
theorem split (y : Cell d) (f : Field d) :
    k.green y f = f y / k.mass + ∫ x, k.regular y x * f x ∂law d := by
  have hs : HasSum (fun n => k.coefficient y n f) (k.green y f) :=
    (k.green_sum y).mapL (ContinuousLinearMap.apply ℝ ℝ f)
  have hi : Integrable (fun x => k.tailDensity (y-x)) (law d) :=
    (Measure.measurePreserving_sub_left (law d) y).integrable_comp_of_integrable
      (L1.integrable_coeFn k.tailDensity)
  have he : (∫ x, k.tailDensity (y-x) * f x ∂law d) =
      (∫ t, k.tailDensity t * f (y-t) ∂law d) := by
    rw [← integral_sub_left_eq_self (fun t => k.tailDensity t * f (y-t)) (law d) y]
    simp only [sub_sub_cancel]
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add, k.initial, (k.tail_test y f).tsum_eq]
  simp only [regular, sub_mul]
  rw [integral_sub (integrable_test hi f) ((field_integrable f).const_mul _), he,
    integral_const_mul]
  change (f y - average f) / k.mass + _ =
    f y / k.mass + (_ - k.mass⁻¹ * average f)
  ring

#print axioms tail_absolute
#print axioms split

end Kernel
end NonLocalLib.Application.S15.Periodic
