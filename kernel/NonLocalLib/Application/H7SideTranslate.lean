module

public import NonLocalLib.Application.H7SideShiftKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation modulus of a one-sided potential in the pivot norm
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

theorem potential_shift (hp : p ∈ Ioc (0:ℝ) 1) (hh : 0 ≤ h) (u : H) :
    ‖S.move h (S.potential p u) - S.potential p u‖ ≤ 2*(h^p/p)*‖u‖ := by
  let v (t : ℝ) := S.field p u (t+h)
  have hv : IntervalIntegrable v volume 0 1 := by
    simpa only [sub_self,add_sub_cancel_right,v] using
      (S.field_int hp.1 u h (1+h)).comp_add_right h
  have hc := (S.move h).intervalIntegral_comp_comm (S.field_int hp.1 u 0 1)
  have hdiff : ‖S.move h (S.potential p u) - ∫ t in (0:ℝ)..1, v t‖ ≤ h^p/p * ‖u‖ := by
    rw [potential,← hc,← intervalIntegral.integral_sub
      ⟨(S.move h).integrable_comp (S.field_int hp.1 u 0 1).1,
        (S.move h).integrable_comp (S.field_int hp.1 u 0 1).2⟩ hv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (kernel_difference hp.1 hh) (norm_nonneg u))
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
      (((kernel_int hp.1 0 1).sub (kernel_translate hp.1 h)).mul_const _)
    apply Eventually.of_forall
    intro t ht
    have hle : kernel p (t+h) ≤ kernel p t :=
      Real.rpow_le_rpow_of_nonpos ht.1 (le_add_of_nonneg_right hh) (sub_nonpos.mpr hp.2)
    unfold v field
    rw [map_smul,S.add h t hh ht.1.le,add_comm h t,← sub_smul,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hle)]
    exact mul_le_mul_of_nonneg_left (S.short _ (add_nonneg ht.1.le hh) _) (sub_nonneg.mpr hle)
  conv => lhs; arg 1; rhs; rw [S.field_split hp.1 hh u]
  rw [add_comm (∫ t in (0:ℝ)..h, S.field p u t),← sub_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hdiff (S.field_bound hp.1 hh u)).trans_eq (by ring))

end Slide

end NonLocalLib.Application.H7.OneSided
