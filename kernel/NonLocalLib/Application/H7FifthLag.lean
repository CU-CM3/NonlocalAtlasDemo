module

public import NonLocalLib.Application.H7FifthHalfLine

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Weakly singular segment kernels and their exact masses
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
variable {Z : Coordinates H E} {P : Response a i V}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {h : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q a₀ b₀ r₀ : ℝ}


namespace Energy

theorem lag_apply (p : ℝ) (g : ℝ → ℝ) (hr : r ∈ Ioc (0:ℝ) 1) :
    (∫ y, lag p r y * g y ∂Slide.segment) =
      ∫ t in (0:ℝ)..r, Slide.kernel p t * g (r-t) := by
  have he : (fun y => lag p r y * g y) =
      (Iio r).indicator (fun y => Slide.kernel p (r-y)*g y) := by
    funext y
    simp only [lag,indicator_apply,mem_Iio,Slide.kernel,ite_mul,zero_mul]
  have hs : Iio r ∩ Ioc 0 1 = Ioo 0 r := by
    ext y
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans hr.2⟩⟩
  have e := intervalIntegral.integral_comp_sub_left
    (a := (0:ℝ)) (b := r) (fun t => Slide.kernel p t * g (r-t)) r
  simp only [sub_zero,sub_self,sub_sub_cancel] at e
  rw [he,Slide.segment,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    hs,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr.1.le]
  exact e

theorem lag_left (hp : 0 < p) (hr : r ∈ Ioc (0:ℝ) 1) :
    (∫ y, lag p r y ∂Slide.segment) = r^p/p := by
  simpa only [mul_one,kernel_mass hp] using lag_apply p (fun _ => 1) hr

theorem lag_right (hp : 0 < p) (hr : r ∈ Ioc (0:ℝ) 1) :
    (∫ y, lag p y r ∂Slide.segment) = (1-r)^p/p := by
  have he : (fun y => lag p y r) =
      (Ioi r).indicator (fun y => Slide.kernel p (y-r)) := by
    funext y
    simp only [lag,indicator_apply,mem_Ioi,Slide.kernel]
  have hs : Ioi r ∩ Ioc 0 1 = Ioc r 1 := by
    ext y
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hr.1.trans h.1,h.2⟩⟩
  rw [he,Slide.segment,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    hs,← intervalIntegral.integral_of_le hr.2,intervalIntegral.integral_comp_sub_right,
    sub_self,kernel_mass hp]

theorem lag_left_int (hp : 0 < p) (hr : r ∈ Ioc (0:ℝ) 1) :
    Integrable (fun y => lag p r y) Slide.segment := by
  by_contra hn
  exact (div_pos (Real.rpow_pos_of_pos hr.1 p) hp).ne'
    ((lag_left hp hr).symm.trans (integral_undef hn))

theorem lag_right_int (hp : 0 < p) (hr : r ∈ Ioc (0:ℝ) 1) :
    Integrable (fun y => lag p y r) Slide.segment := by
  rcases hr.2.eq_or_lt with h|h
  · refine (integrable_zero _ _ _).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (lag_zero p (not_lt.mpr (hy.2.trans_eq h.symm))).symm
  by_contra hn
  exact (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr h) p) hp).ne'
    ((lag_right hp hr).symm.trans (integral_undef hn))

#print axioms lag_apply
#print axioms lag_right_int

end Energy

end NonLocalLib.Application.H7.Fifth
