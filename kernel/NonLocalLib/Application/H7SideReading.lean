module

public import NonLocalLib.Application.H7SideJump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing translation errors to the same scalar integral in either orientation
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

structure Reading (L : Direction i m) (T : Direction i n) (e : H) where
  J : H ≃ₗᵢ[ℝ] Pivot
  one : ∀ᵐ x ∂Slide.segment, J e x = 1
  coord : ∀ v, ∀ᵐ x ∂Slide.segment, J (L.x v) x = x * J v x
  forward : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, ∀ᵐ x ∂Slide.segment, J (L.S.move t v) x =
    if t < x then J v (x-t) else 0
  backward : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, ∀ᵐ x ∂Slide.segment, x+t ≤ 1 →
    J (T.S.move t v) x = J v (x+t)

namespace Reading
variable (A : Reading L T e)

omit [CompleteSpace H] in
theorem jump_le (ht : t ∈ Icc (0:ℝ) 1) (v : H) :
    (∫ x, jump (A.J v) t x ∂Slide.segment) ≤ ‖L.S.move t v - v‖^2 := by
  rw [← A.J.norm_map (L.S.move t v - v),map_sub,square]
  apply integral_mono_ae ((jump_int _ ht).mono_measure Measure.restrict_le_self) (squared _)
  filter_upwards [A.forward _ ht v,Lp.coeFn_sub (A.J (L.S.move t v)) (A.J v)] with x hx he
  rw [jump,Set.indicator_apply,he,Pi.sub_apply,hx]
  split
  next hy =>
    rw [ite_eq_left hy.1]
    exact le_of_eq (by ring)
  exact sq_nonneg _

omit [CompleteSpace H] in
theorem back_le (ht : t ∈ Icc (0:ℝ) 1) (v : H) :
    (∫ x, jump (A.J v) t x ∂Slide.segment) ≤ ‖T.S.move t v - v‖^2 := by
  rw [← same _ ht.1,← A.J.norm_map (T.S.move t v - v),map_sub,square]
  apply integral_mono_ae ((hop_int _ ht).mono_measure Measure.restrict_le_self) (squared _)
  filter_upwards [A.backward _ ht v,Lp.coeFn_sub (A.J (T.S.move t v)) (A.J v)] with x hx he
  rw [hop,jump,Set.indicator_apply,he,Pi.sub_apply]
  split
  next hy =>
    rw [hx hy.2,add_sub_cancel_right]
  exact sq_nonneg _

end Reading

end UnitGrid

end NonLocalLib.Application.H7.OneSided
