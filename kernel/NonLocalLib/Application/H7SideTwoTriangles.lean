module

public import NonLocalLib.Application.H7SideInterpolate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two ordered regions give the product of the interval means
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

def half (u v : Pivot) (x y : ℝ) := if y < x then v x * u y else 0

theorem half_int (u v : Pivot) :
    Integrable (Function.uncurry (half u v)) (Slide.segment.prod Slide.segment) := by
  have he : Function.uncurry (half u v) = {z : ℝ × ℝ | z.2 < z.1}.indicator
      (fun z => v z.1*u z.2) := by
    funext z
    simp [Function.uncurry,half,Set.indicator_apply]
  rw [he]
  exact ((integrable v).mul_prod (integrable u)).indicator
    (measurableSet_lt measurable_snd measurable_fst)

theorem add_half (u v : Pivot) :
    (∫ x, ∫ y, half u v x y ∂Slide.segment ∂Slide.segment) +
      (∫ y, ∫ x, half v u y x ∂Slide.segment ∂Slide.segment) =
      (∫ x, v x ∂Slide.segment) * ∫ y, u y ∂Slide.segment := by
  have ha := half_int u v
  have hb := half_int v u
  rw [integral_integral_swap hb]
  have he (x : ℝ) (h₁ : Integrable (half u v x) Slide.segment)
      (h₂ : Integrable (fun y => half v u y x) Slide.segment) :
      (∫ y, half u v x y ∂Slide.segment) + (∫ y, half v u y x ∂Slide.segment) =
        v x * ∫ y, u y ∂Slide.segment := by
    rw [← integral_add h₁ h₂,← integral_const_mul]
    apply integral_congr_ae
    have h : ∀ᵐ y ∂Slide.segment, y ≠ x := by
      rw [ae_iff]
      simp only [not_not]
      exact measure_singleton x
    filter_upwards [h] with y hy
    rcases hy.lt_or_gt with h|h
    · simp [half,h,h.not_gt]
    simp [half,h,h.not_gt,mul_comm]
  have hadd := integral_add ha.integral_prod_left hb.integral_prod_right
  simp only [Function.uncurry] at hadd
  rw [← hadd,← integral_mul_const]
  exact integral_congr_ae ((ha.prod_right_ae.and hb.prod_left_ae).mono
    fun x hx => he x hx.1 hx.2)

theorem half_formula (u v : H) :
    ⟪L.S.potential 1 u,v⟫ =
      ∫ x, ∫ y, half (A.J u) (A.J v) x y ∂Slide.segment ∂Slide.segment := by
  rw [← A.J.inner_map_map,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.read_first u,ae_restrict_mem measurableSet_Ioc] with x he hx
  have hm : Iio x ∩ Ioc 0 1 = Ioo 0 x := by
    ext t
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans hx.2⟩⟩
  have eq : half (A.J u) (A.J v) x =
      (Iio x).indicator (fun y => A.J v x * A.J u y) := by
    funext y
    simp [half,Set.indicator_apply]
  have hr : Slide.segment.restrict (Iio x) = volume.restrict (Ioo 0 x) := by
    unfold Slide.segment
    rw [Measure.restrict_restrict measurableSet_Iio,hm]
  rw [Real.inner_apply,he,eq,integral_indicator measurableSet_Iio,hr,← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hx.1.le,integral_const_mul,mul_comm]

end Reading

end UnitGrid

end NonLocalLib.Application.H7.OneSided
