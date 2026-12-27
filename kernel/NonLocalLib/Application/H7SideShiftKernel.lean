module

public import NonLocalLib.Application.H7SideSlide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact mass of the translated weakly singular kernel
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

theorem kernel_translate (hp : 0 < p) (h : ℝ) :
    IntervalIntegrable (fun t => kernel p (t+h)) volume 0 1 := by
  simpa only [sub_self,add_sub_cancel_right] using (kernel_int hp h (1+h)).comp_add_right h

theorem kernel_difference (hp : 0 < p) (hh : 0 ≤ h) :
    (∫ t in (0:ℝ)..1, kernel p t - kernel p (t+h)) ≤ h^p/p := by
  rw [intervalIntegral.integral_sub (kernel_int hp _ _) (kernel_translate hp h),
    intervalIntegral.integral_comp_add_right,zero_add,kernel_mass hp]
  have he := intervalIntegral.integral_add_adjacent_intervals (kernel_int hp 0 h)
    (kernel_int hp h (1+h))
  rw [kernel_mass hp,kernel_mass hp,Real.one_rpow] at *
  have ha := Real.one_le_rpow (show 1 ≤ 1+h by linarith) hp.le
  linarith only [he,div_le_div_of_nonneg_right ha hp.le]

omit [CompleteSpace H] in
theorem field_split (hp : 0 < p) (hh : 0 ≤ h) (u : H) :
    S.potential p u = (∫ t in (0:ℝ)..h, S.field p u t) +
      ∫ t in (0:ℝ)..1, S.field p u (t+h) := by
  rw [intervalIntegral.integral_comp_add_right,zero_add,
    intervalIntegral.integral_add_adjacent_intervals (S.field_int hp _ _ _) (S.field_int hp _ _ _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (S.field_int hp u 0 1) (S.field_int hp u 1 (1+h))]
  have hz : (∫ t in (1:ℝ)..1+h, S.field p u t) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun t ht => by rw [field,S.vanish t ht.1.le,smul_zero]
  rw [hz,add_zero,potential]

end Slide

end NonLocalLib.Application.H7.OneSided
