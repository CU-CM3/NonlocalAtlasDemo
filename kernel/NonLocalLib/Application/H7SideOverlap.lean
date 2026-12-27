module

public import NonLocalLib.Application.H7SideDecompose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compare the overlap of the endpoint power with its missing square mass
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

namespace Power

theorem kernel_pair {y z : ℝ} (hp : p < 1) (hy : 0 < y) (hz : y ≤ z) :
    kernel (2*p-1) z ≤ kernel p y * kernel p z ∧
    kernel p y * kernel p z ≤ kernel (2*p-1) y := by
  have he (u : ℝ) (hu : 0 < u) : kernel (2*p-1) u = kernel p u * kernel p u := by
    unfold kernel
    rw [← Real.rpow_add hu]
    congr 1
    ring
  rw [he y hy,he z (hy.trans_le hz)]
  have hl : kernel p z ≤ kernel p y :=
    Real.rpow_le_rpow_of_nonpos hy hz (sub_nonpos.mpr hp.le)
  exact ⟨mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg (hy.trans_le hz).le _),
    mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hy.le _)⟩

theorem lower (hp : p ∈ Ioo (1/2:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ r in t..1, kernel (2*p-1) r) ≤ ∫ r in t..1, kernel p (r-t) * kernel p r := by
  have hq : 0 < 2*p-1 := by linarith [hp.1]
  have hi : IntervalIntegrable (fun y => kernel (2*p-1) (y-t)) volume t 1 := by
    simpa only [sub_add_cancel] using (kernel_int hq (t-t) (1-t)).comp_sub_right t
  rw [intervalIntegral.integral_of_le ht.2,intervalIntegral.integral_of_le ht.2]
  have hc : IntegrableOn (fun r => kernel p (r-t) * kernel p r) (Ioc t 1) := by
    apply Integrable.mono' hi.1
    · apply Measurable.aestronglyMeasurable
      unfold kernel
      fun_prop
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h := sub_pos.mpr hr.1
    rw [Real.norm_of_nonneg (show 0 ≤ kernel p (r-t) * kernel p r from mul_nonneg (Real.rpow_nonneg h.le _)
      (Real.rpow_nonneg (ht.1.trans hr.1.le) _))]
    exact (kernel_pair hp.2 h (sub_le_self _ ht.1)).2
  apply integral_mono_ae (kernel_int hq _ _).1 hc
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (kernel_pair hp.2 (sub_pos.mpr hr.1) (sub_le_self _ ht.1)).1
end Power

end NonLocalLib.Application.H7.OneSided
