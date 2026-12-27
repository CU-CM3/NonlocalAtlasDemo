module

public import NonLocalLib.Application.E6LocalOrderLevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncation above any positive level produces an integrable test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable {η : E → ℝ} {β : ContDiffBump (0:E)}

theorem weighted_k (n : ℕ) (x : E) (hi : Integrable u) :
    Integrable (fun y => reflectTest (kernelAt E n) x y * u y) := by
  obtain ⟨K,hK⟩ := (compact_k (E:=E) n).exists_bound_of_continuous (smooth_k n).continuous
  exact hi.bdd_mul (reflectTest_smooth (smooth_k n) x).continuous.aestronglyMeasurable
    (c := K) (Eventually.of_forall fun y => hK (x-y))

theorem integrable_level (hm : Measurable u) (hb : ∀ᵐ x, |u x| ≤ B)
    (hg : Measurable g) (hi : Integrable g) (ht : ∀ᵐ x, u x ≤ ε + g x) (n : ℕ) :
    Integrable (level ε ∘ blend (kernelAt E n) u) := by
  have hη := (smooth_k (E:=E) n).continuous.measurable
  refine (total_k hg hi n).1.abs.mono' ((level_cont ε).measurable.comp
    (blend_meas hη hm)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,Function.comp_apply,level,abs_of_nonneg (le_max_right _ _)]
  apply max_le _ (abs_nonneg _)
  apply sub_le_iff_le_add'.mpr
  apply le_trans _ (add_le_add le_rfl (le_abs_self _))
  have hi₁ : Integrable (reflectTest (kernelAt E n) x) := (int_k n).comp_sub_left x
  have heq : (∫ y, reflectTest (kernelAt E n) x y * ε) = ε := by
    rw [integral_mul_const,show (∫ y, reflectTest (kernelAt E n) x y) = 1 from
      (integral_sub_left_eq_self _ _ x).trans (bump E n).integral_normed,one_mul]
  change (∫ y, reflectTest (kernelAt E n) x y * u y) ≤ ε +
    (∫ y, reflectTest (kernelAt E n) x y * g y)
  rw [← heq,← integral_add (hi₁.mul_const ε) (weighted_k n x hi)]
  apply integral_mono_ae (blend_int (int_k n) hm hb x) ((hi₁.mul_const _).add (weighted_k n x hi))
  filter_upwards [ht] with y hy
  rw [Pi.add_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left hy ((bump E n).nonneg_normed _)

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
