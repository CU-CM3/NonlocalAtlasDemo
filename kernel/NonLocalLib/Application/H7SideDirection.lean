module

public import NonLocalLib.Application.H7SideAdjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recover a zero-trace function from its derivative along a translation

The coordinate is measured from the active endpoint, x on the left and 1−x on the right.
The ordinary derivative is taken in the same orientation. The identities in this structure
are first-order data. No fractional product or approximation estimate is assumed.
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

structure Direction (i : X →ₗ[ℝ] H) (m : X →ₗ[ℝ] X) where
  S : Slide H
  d : X →ₗ[ℝ] H
  x : H →L[ℝ] H
  bound : ∀ v, ‖x v‖ ≤ ‖v‖
  coord : ∀ u, i (m u) = x (i u)
  product : ∀ u, d (m u) = i u + x (d u)
  translate : ∀ t, 0 ≤ t → ∀ v, S.move t (x v) = x (S.move t v) - t • S.move t v
  deriv : ∀ u t, t ∈ Ioo (0:ℝ) 1 →
    HasDerivAt (fun r => S.move r (i u)) (-(S.move t (d u))) t

namespace Direction
variable (L : Direction i m)

theorem primitive (u : X) : L.S.potential 1 (L.d u) = i u := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (L.S.cont (i u)).continuousOn (L.deriv u)
    (((L.S.cont (L.d u)).intervalIntegrable _ _).neg)
  rw [intervalIntegral.integral_neg,L.S.vanish 1 le_rfl,L.S.zero,zero_sub,neg_inj] at h
  simpa only [Slide.potential,Slide.field,Slide.kernel,sub_self,Real.rpow_zero,one_smul] using h

theorem shifted (u : X) (ht : 0 ≤ t) : ‖L.S.move t (i u) - i u‖ ≤ 2*t*‖L.d u‖ := by
  rw [← L.primitive u]
  simpa only [Real.rpow_one,div_one] using
    L.S.potential_shift (right_mem_Ioc.mpr zero_lt_one) ht (L.d u)

end Direction

end NonLocalLib.Application.H7.OneSided
