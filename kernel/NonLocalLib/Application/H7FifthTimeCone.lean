module

public import NonLocalLib.Application.H7FifthConstructive

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · A time-convolution triangle on every finite horizon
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


abbrev slabTime (t : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 t)

theorem tri_vertical {u : ℝ} (hu : u ∈ Ioc 0 t) (p q : ℝ) :
    (∫ r, tri p q r u ∂slabTime t) = kernel (p+q) u * betaValue p q := by
  have he : (fun r => tri p q r u) = (Iio u).indicator
      (fun r => kernel p r * kernel q (u-r)) := by
    funext r
    simp [tri,Set.indicator_apply]
  have h : Iio u ∩ Ioc 0 t = Ioo 0 u := by
    ext r
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans hu.2⟩⟩
  unfold slabTime
  rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    h,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hu.1.le,
    beta_scaled p q hu.1]

theorem cone_integral (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    Integrable (Function.uncurry (tri p q)) ((slabTime t).prod (slabTime t)) := by
  apply (integrable_prod_iff (tri_meas p q).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    change Integrable (tri p q u) (slabTime t)
    unfold tri slabTime
    rw [integrable_indicator_iff measurableSet_Ioi,IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi,inter_comm,Ioc_inter_Ioi,max_eq_right hu.1.le]
    have h := (kernel_int hq (u-u) (t-u)).comp_sub_right u
    rw [sub_add_cancel,sub_add_cancel] at h
    exact h.1.const_mul _
  have hc : Continuous (fun u : ℝ => (t-u)^q/q) :=
    ((continuous_const.sub continuous_id).rpow_const
      (fun _ => Or.inr hq.le)).div_const _
  apply Integrable.congr ((kernel_int hp 0 t).mul_continuousOn hc.continuousOn).1
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have he : (fun y => ‖tri p q u y‖) = tri p q u := by
    funext y
    unfold tri
    rw [Set.indicator_apply]
    split
    · next hy =>
        exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt hy)) _))
    exact norm_zero
  symm
  change (∫ y, ‖tri p q u y‖ ∂slabTime t) = kernel p u * ((t-u)^q/q)
  rw [he]
  unfold tri slabTime
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_comm,Ioc_inter_Ioi,max_eq_right hu.1.le,
    ← intervalIntegral.integral_of_le hu.2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right,sub_self,kernel_mass hq]

#print axioms cone_integral

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
