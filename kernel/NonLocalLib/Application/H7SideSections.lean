module

public import NonLocalLib.Application.H7SideTriangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two orders of integration on the Volterra triangle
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

namespace Slide
variable (S : Slide H)

theorem vertical (ht : t ∈ Ioc (0:ℝ) 1) (p q : ℝ) :
    (∫ r, tri p q r t ∂segment) = kernel (p+q) t * betaValue p q := by
  have he : (fun r => tri p q r t) = (Iio t).indicator
      (fun r => kernel p r * kernel q (t-r)) := by
    funext r
    simp [tri,Set.indicator_apply]
  have hs : Iio t ∩ Ioc 0 1 = Ioo 0 t := by
    ext r
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩⟩
  unfold segment
  rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    hs,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.1.le,
    beta_scaled p q ht.1]

theorem horizontal (p : ℝ) (hq : 0 < q) (ht : t ∈ Ioc (0:ℝ) 1) (u : H) :
    (∫ y, tri p q t y • S.move y u ∂segment) = S.field p (S.potential q u) t := by
  have he : (fun y => tri p q t y • S.move y u) = (Ioi t).indicator
      (fun y => (kernel p t * kernel q (y-t)) • S.move y u) := by
    funext y
    by_cases h : t < y <;> simp [tri,h]
  have hzero : (∫ y in (1:ℝ)..1+t, (kernel p t * kernel q (y-t)) • S.move y u) = 0 := by
    rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right ht.1.le)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun y hy => by rw [S.vanish _ hy.1.le,smul_zero]
  unfold segment
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_comm,Ioc_inter_Ioi,max_eq_right ht.1.le,← intervalIntegral.integral_of_le ht.2,
    field,potential,← (S.move t).intervalIntegral_comp_comm (S.field_int hq u 0 1),
    ← intervalIntegral.integral_smul]
  have had := (kernel_int hq (t-t) (1-t)).comp_sub_right t
  have h₁ : IntervalIntegrable (fun y => kernel q (y-t)) volume t 1 := by
    simpa only [sub_add_cancel] using had
  have h₂ : IntervalIntegrable (fun y => kernel q (y-t)) volume 1 (1+t) := by
    simpa only [sub_add_cancel] using (kernel_int hq (1-t) (1+t-t)).comp_sub_right t
  rw [← add_zero (∫ y in t..1, _),← hzero,intervalIntegral.integral_add_adjacent_intervals
    ((h₁.const_mul _).smul_continuousOn (S.cont u).continuousOn)
    ((h₂.const_mul _).smul_continuousOn (S.cont u).continuousOn)]
  have shift := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=1)
    (fun y => (kernel p t * kernel q (y-t)) • S.move y u) t
  rw [zero_add] at shift
  rw [← shift]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro r hr
  simp only [add_sub_cancel_left,field,map_smul,S.add _ _ ht.1.le hr.1,
    mul_smul,add_comm r t]

end Slide

end NonLocalLib.Application.H7.OneSided
