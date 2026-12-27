module

public import NonLocalLib.Application.H7SideInteraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convolving two one-sided powers on an initial interval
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

def betaValue (p q : ℝ) :=
  ∫ r in (0:ℝ)..1, kernel p r * kernel q (1-r)

theorem beta_scaled (p q : ℝ) (ht : 0 < t) :
    (∫ r in (0:ℝ)..t, kernel p r * kernel q (t-r)) = kernel (p+q) t * betaValue p q := by
  have he := intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
    (fun r => kernel p r * kernel q (t-r)) ht.ne'
  rw [mul_zero,mul_one,smul_eq_mul] at he
  refine (show _ = t * ∫ r in (0:ℝ)..1, kernel p (t*r) * kernel q (t-t*r)
    by rw [he,mul_inv_cancel_left₀ ht.ne']).trans ?_
  rw [← intervalIntegral.integral_const_mul,betaValue,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro r hr
  have hx := sub_nonneg.mpr hr.2
  have hf : t * t^(p-1) * t^(q-1) = t^(p+q-1) := by
    rw [mul_assoc,← Real.rpow_add ht,mul_comm,← Real.rpow_add_one ht.ne']
    congr 1
    ring
  simp only [kernel]
  rw [show t - t*r = t*(1-r) by ring,Real.mul_rpow ht.le hr.1,
    Real.mul_rpow ht.le hx]
  calc
    _ = t * t^(p-1) * t^(q-1) * (r^(p-1)*(1-r)^(q-1)) := by ring
    _ = _ := by rw [hf]

theorem beta_int (hp : 0 < p) (hq : 0 < q) :
    IntervalIntegrable (fun r => kernel p r * kernel q (1-r)) volume 0 1 := by
  apply IntervalIntegrable.trans (b:=1/2)
  · apply (kernel_int hp _ _).mul_continuousOn
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    exact (continuousOn_const.sub continuousOn_id).rpow_const
      (fun x hx => Or.inl (show 1 - x ≠ 0 by linarith [hx.2]))
  have h := (kernel_int hq (1-1/2) (1-1)).comp_sub_left 1
  rw [sub_sub_cancel,sub_sub_cancel] at h
  apply h.continuousOn_mul
  rw [uIcc_of_le (by norm_num : (1:ℝ)/2 ≤ 1)]
  exact continuousOn_id.rpow_const (fun x hx => Or.inl (show x ≠ 0 by linarith [hx.1]))

end Slide

end NonLocalLib.Application.H7.OneSided
