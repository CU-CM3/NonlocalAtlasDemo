module

public import NonLocalLib.Application.I6GradedRampMaps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bounded trace as an adjoint on weighted profiles
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open H7Continue Reference
variable {d N M k : ℕ} {h C A ρ s Y γ a b r t : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {y : ℝ} {u v : F}
open NonLocalLib.Kernel.Extension
namespace Cylinder

variable (F)

def vertical (x : H) : Pair F H := WithLp.toLp 2 ((0:F),-x)

def testing (s : ℝ) (x : H) (y : ℝ) := reciprocal s y • vertical F x

theorem testing_sq (s y : ℝ) (x : H) :
    ‖testing F s x y‖^2 = reciprocal s y ^ 2 * ‖x‖^2 := by
  rw [testing,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,WithLp.prod_norm_sq_eq_of_L2]
  change _ * (‖(0:F)‖^2+‖-x‖^2) = _
  simp

theorem testing_mem (S : Scale s Y) (x : H) :
    MemLp (testing F s x) 2 (measure Y) := by
  have h : StronglyMeasurable (testing F s x) :=
    (reciprocal_meas _).stronglyMeasurable.smul stronglyMeasurable_const
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable]
  simp_rw [testing_sq]
  exact (reciprocal_int S).mul_const _

def testingMap (S : Scale s Y) : H →ₗ[ℝ] Space F H Y where
  toFun x := (testing_mem F S x).toLp _
  map_add' u v := by
    have h : testing F s (u+v) = testing F s u + testing F s v := by
      ext1 y
      rw [Pi.add_apply,testing,testing,testing,← smul_add]
      congr 1
      apply WithLp.ofLp_injective 2
      ext <;> simp [vertical,add_comm]
    apply Lp.ext
    apply (testing_mem F S (u+v)).coeFn_toLp.trans
    rw [h,← (testing_mem F S u).toLp_add (testing_mem F S v)]
    exact ((testing_mem F S u).add (testing_mem F S v)).coeFn_toLp.symm
  map_smul' c v := by
    have h : testing F s (c • v) = c • testing F s v := by
      ext1 y
      rw [Pi.smul_apply,testing,testing,smul_comm c]
      congr 1
      apply WithLp.ofLp_injective 2
      ext <;> simp [vertical]
    apply Lp.ext
    apply (testing_mem F S (c • v)).coeFn_toLp.trans
    rw [h,RingHom.id_apply,← (testing_mem F S v).toLp_const_smul c]
    exact ((testing_mem F S v).const_smul c).coeFn_toLp.symm

def dual (S : Scale s Y) : H →L[ℝ] Space F H Y :=
  (testingMap F S).mkContinuous (√(∫ y, reciprocal s y ^ 2 ∂measure Y)) fun x => by
    have he : ‖testingMap F S x‖^2 = (∫ y, reciprocal s y ^ 2 ∂measure Y)*‖x‖^2 := by
      rw [square,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [(testing_mem F S x).coeFn_toLp] with y hy
      change ‖(testing_mem F S x).toLp _ y‖^2 = _
      rw [hy,testing_sq]
    exact le_of_eq (by rw [← Real.sqrt_sq (norm_nonneg (testingMap F S x)),he,
      Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)])

theorem dual_rep (S : Scale s Y) (x : H) :
    ⇑(dual F S x) =ᵐ[measure Y] testing F s x := (testing_mem F S x).coeFn_toLp

end Cylinder

end NonLocalLib.Application.I6.Graded
