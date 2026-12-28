module

public import NonLocalLib.Application.H7FifthMesh

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Reflected cell indicators derived from the two one-sided readings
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
variable  {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {h : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : Reading L M e) (A' : Reading M L e)


namespace UnitMesh

theorem shifted_one (ht : t ∈ Icc (0:ℝ) 1) : ∀ᵐ x ∂Slide.segment,
    A.J (L.S.move t e) x = (Ioc t 1).indicator (fun _ => (1:ℝ)) x := by
  have ho := (measurePreserving_sub_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae
    (ae_imp_of_ae_restrict A.one)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,A.forward t ht e,ae_restrict_of_ae ho] with x hx h he
  rw [h,indicator_apply]
  by_cases hh : t < x
  · rw [ite_eq_left hh,ite_eq_left (show x ∈ Ioc t 1 from ⟨hh,hx.2⟩)]
    exact he ⟨sub_pos.mpr hh,(sub_le_self _ ht.1).trans hx.2⟩
  · rw [ite_eq_right hh,ite_eq_right (show x ∉ Ioc t 1 from fun hm => hh hm.1)]

include A in
theorem shifted_mass (ht : t ∈ Icc (0:ℝ) 1) : ⟪L.S.move t e,e⟫ = 1-t := by
  rw [A.mass,integral_congr_ae (shifted_one A ht),integral_indicator measurableSet_Ioc,
    setIntegral_const,smul_eq_mul,mul_one,Slide.segment,measureReal_restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc ht.1 le_rfl),Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr ht.2)]

include A in
theorem shifted_norm (ht : t ∈ Icc (0:ℝ) 1) : ⟪L.S.move t e,L.S.move t e⟫ = 1-t := by
  rw [← shifted_mass A ht,← A.J.inner_map_map,← A.J.inner_map_map,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shifted_one A ht,A.one] with x hx he
  simp only [Real.inner_apply,hx,he,indicator_apply]
  split <;> simp

include A A' in
theorem opposite (P : L.S.Paired M.S) (ht : t ∈ Icc (0:ℝ) 1) :
    L.S.move t e + M.S.move (1-t) e = e := by
  have hh : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have ho : ⟪L.S.move t e,M.S.move (1-t) e⟫ = 0 := by
    rw [P _ ht.1,M.S.add _ _ ht.1 hh.1,add_sub_cancel,M.S.vanish _ le_rfl,inner_zero_right]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,shifted_norm A ht,
    shifted_norm A' hh,shifted_mass A ht,shifted_mass A' hh,real_inner_comm (L.S.move t e) e,
    real_inner_comm (M.S.move (1-t) e) e,real_inner_comm (L.S.move t e) (M.S.move (1-t) e),ho,
    show ⟪e,e⟫ = 1 by rw [real_inner_self_eq_norm_sq,A.unit_norm,one_pow]]
  ring

#print axioms opposite

end UnitMesh

end NonLocalLib.Application.H7.Fifth
