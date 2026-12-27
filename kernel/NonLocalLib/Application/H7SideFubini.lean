module

public import NonLocalLib.Application.H7SideRepresentative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing the translated Bochner integrals against all interval-space indicators
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide
open Direction Power
variable {r z : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a₀ b₀ x y : ℝ}
namespace UnitGrid

namespace Reading
variable (A : Reading L T e)

omit [CompleteSpace H] in
theorem data_int (hp : 0 < p) (v : H) :
    Integrable (Function.uncurry (integrand p (A.J v))) (Slide.segment.prod Slide.segment) := by
  apply (integrable_prod_iff (meas p (A.J v)).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (integrable (A.J (L.S.field p v t))).congr (A.read_field p v ⟨ht.1.le,ht.2⟩)
  apply Integrable.mono' (((kernel_int hp 0 1).1).mul_const (‖v‖^2+1))
    (meas p (A.J v)).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact A.integrand_bound p v ⟨ht.1.le,ht.2⟩

theorem integral_test {U : Set ℝ} (hu : MeasurableSet U) (v : Pivot) :
    ⟪indicatorConstLp 2 hu (measure_ne_top Slide.segment U) (1:ℝ),v⟫ =
      ∫ x in U, v x ∂Slide.segment := by
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
  simp only [Real.inner_apply,one_mul]

theorem read_potential (hp : 0 < p) (v : H) :
    ⇑(A.J (L.S.potential p v)) =ᵐ[Slide.segment]
      fun x => ∫ t, integrand p (A.J v) t x ∂Slide.segment := by
  have hi := A.data_int hp v
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (integrable _) hi.integral_prod_right
  intro U hu _
  have hj : Integrable (Function.uncurry (integrand p (A.J v)))
      (Slide.segment.prod (Slide.segment.restrict U)) :=
    hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  let b := indicatorConstLp 2 hu (measure_ne_top Slide.segment U) (1:ℝ)
  let R : H →L[ℝ] ℝ := (innerSL ℝ b).comp A.J.toContinuousLinearEquiv.toContinuousLinearMap
  simp only [Function.uncurry]
  rw [← integral_test hu,← integral_integral_swap hj]
  change R (L.S.potential p v) = _
  rw [potential,intervalIntegral.integral_of_le zero_le_one,
    ← R.integral_comp_comm (L.S.field_int hp v 0 1).1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change ⟪b,A.J (L.S.field p v t)⟫ = _
  unfold b
  rw [integral_test hu]
  exact integral_congr_ae (ae_restrict_of_ae (A.read_field p v ⟨ht.1.le,ht.2⟩))

end Reading

end UnitGrid

end NonLocalLib.Application.H7.OneSided
