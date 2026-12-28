module

public import NonLocalLib.Application.H7FifthCoordinate
public import NonLocalLib.Application.H7FifthMoves

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Adjointness, support and coordinate commutation for physical translations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
open Direction Power UnitGrid
open NonLocalLib.Application.H7Continue (b)
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q a₀ b₀ r₀ : ℝ}
namespace Interval
namespace Physical


theorem moved_inner (t : ℝ) (u v : Pivot) : ⟪move t u,v⟫ =
    ∫ x, extend u (x-t) * extend v x := by
  rw [L2.inner_def,← integral_indicator (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
  have hs := (measurePreserving_sub_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae
    (extend_value u)
  apply integral_congr_ae
  filter_upwards [hs,extend_value v,ae_imp_of_ae_restrict (move_value t u)] with x hx hv he
  by_cases h : x ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem h,Real.inner_apply,he h,hv,indicator_of_mem h,hx]
  rw [indicator_of_notMem h,hv,indicator_of_notMem h,mul_zero]

theorem paired : forward.Paired backward := by
  intro t _ u v
  change ⟪move t u,v⟫ = ⟪u,move (-t) v⟫
  rw [real_inner_comm (move (-t) v),moved_inner,moved_inner,
    ← integral_add_right_eq_self (fun x => extend u (x-t)*extend v x) t]
  apply integral_congr_ae
  filter_upwards with x
  rw [add_sub_cancel_right,sub_neg_eq_add,mul_comm]

theorem value_left (ht : 0 ≤ t) (u : Pivot) :
    ∀ᵐ x ∂Slide.segment, move t u x = if t < x then u (x-t) else 0 := by
  filter_upwards [move_value t u,ae_restrict_mem measurableSet_Ioc] with x he hx
  rw [he,indicator_apply]
  simp only [mem_Ioc,sub_pos,(sub_le_self x ht).trans hx.2,and_true]

theorem value_right (ht : 0 ≤ t) (u : Pivot) :
    ∀ᵐ x ∂Slide.segment, x+t ≤ 1 → move (-t) u x = u (x+t) := by
  filter_upwards [move_value (-t) u,ae_restrict_mem measurableSet_Ioc] with x he hx h
  rw [he,sub_neg_eq_add,indicator_of_mem (show x+t ∈ Ioc (0:ℝ) 1 from
    ⟨add_pos_of_pos_of_nonneg hx.1 ht,h⟩)]

theorem translate (t : ℝ) (u : Pivot) : move t (coord u) = coord (move t u) - t • move t u := by
  have hs := (measurePreserving_sub_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae
    (ae_imp_of_ae_restrict (coord_value u))
  apply Lp.ext
  filter_upwards [move_value t (coord u),coord_value (move t u),move_value t u,ae_restrict_of_ae hs,
    Lp.coeFn_sub (coord (move t u)) (t • move t u),Lp.coeFn_smul t (move t u)]
      with x hx hy hz he hd ht
  rw [hx,hd,Pi.sub_apply,hy,ht,Pi.smul_apply,smul_eq_mul,hz]
  by_cases h : x-t ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem h,indicator_of_mem h,he h,sub_mul]
  rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero,mul_zero,sub_zero]

theorem translate' (t : ℝ) (u : Pivot) :
    move (-t) (complement u) = complement (move (-t) u) - t • move (-t) u := by
  change move (-t) (u-coord u) = move (-t) u - coord (move (-t) u) - t • move (-t) u
  rw [map_sub,translate,neg_smul,sub_neg_eq_add,sub_add_eq_sub_sub]

#print axioms paired
#print axioms translate'

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
