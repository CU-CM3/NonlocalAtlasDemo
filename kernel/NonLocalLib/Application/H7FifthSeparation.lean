module

public import NonLocalLib.Application.H7FifthConstantLoad

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Density of the zero-trace primitives in the real pivot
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
variable (hs : s ∈ Ioo (0:ℝ) 1) (hr : 3/4 < s)



theorem no_constant {f : Pivot} {c : ℝ} (he : backward.potential 1 f = c • unit) :
    c = 0 := by
  by_contra hn
  let h := c^2/(1+‖f‖^2+c^2)
  have hp : 0 < h := by unfold h; positivity
  have hh : h ≤ 1 := by
    unfold h
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hm : ‖unit-backward.move h unit‖^2 = h := by
    have ht : h ∈ Icc (0:ℝ) 1 := ⟨hp.le,hh⟩
    let A := reverseReader baseL baseR rfl rfl rfl
    have h₀ : ⟪backward.move h unit,unit⟫ = 1-h := UnitMesh.shifted_mass A ht
    have h₁ : ⟪backward.move h unit,backward.move h unit⟫ = 1-h := UnitMesh.shifted_norm A ht
    have h₂ : ‖unit‖ = 1 := A.unit_norm
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
      h₀,h₁,real_inner_comm (backward.move h unit),h₀,real_inner_self_eq_norm_sq,h₂]
    ring
  have hi := backward.first_split hp.le f
  rw [he,map_smul,← sub_eq_iff_eq_add,← smul_sub] at hi
  have hb := backward.field_bound one_pos hp.le f
  simp only [field,Slide.kernel,sub_self,Real.rpow_zero,one_smul,Real.rpow_one,div_one,← hi,
    norm_smul] at hb
  have hd := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hb 2
  rw [mul_pow,hm,Real.norm_eq_abs,sq_abs,mul_pow] at hd
  have hn' : c^2 ≤ h * ‖f‖^2 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    exact (mul_comm _ _).trans_le (hd.trans_eq (by ring))
  have hd' : h*(1+‖f‖^2+c^2) = c^2 := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_nonneg hp.le (sq_nonneg c)]

include hs in
theorem separates {f : Pivot}
    (he : ∀ y, ⟪f,interval.embed hs y⟫ = 0) : f = 0 := by
  let c := ⟪backward.potential 1 f,unit⟫
  have h : backward.potential 1 f = c • unit := by
    apply ext_inner_right ℝ
    intro v
    have hh : ‖unit‖ = 1 := (direct hs).unit_norm
    obtain ⟨y,hy⟩ := interval.slope_onto hs (v-⟪v,unit⟫ • unit) (by
      change ⟪v-⟪v,unit⟫ • unit,unit⟫ = _
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hh,one_pow,mul_one,sub_self])
    have h' := he y
    rw [interval.embed_eq,hy] at h'
    change ⟪f,forward.potential 1 _⟫ = 0 at h'
    rw [← backward.pairing paired.symm one_pos,inner_sub_right,real_inner_smul_right] at h'
    rw [real_inner_smul_left,real_inner_comm v unit]
    exact (sub_eq_zero.mp h').trans (mul_comm _ _)
  rw [no_constant h,zero_smul] at h
  exact backward.first_injective (h.trans (backward.op one_pos).map_zero.symm)

#print axioms separates

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
