module

public import NonLocalLib.Application.H7FifthSmoothData

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · A nonzero smooth datum from a constant strong load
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


theorem raw_unit (hp : 0 < p) :
    ∀ᵐ x ∂Slide.segment, rawIntegral p unit x = x^p/p := by
  filter_upwards [left_value hp unit,left_one hp] with x hx he
  exact hx.symm.trans he

theorem endpoint_unit (hp : 0 < p) : rawIntegral p unit 1 = 1/p := by
  have he := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) (Slide.kernel p) 1
  rw [sub_self,sub_zero,kernel_mass hp,Real.one_rpow] at he
  rw [rawIntegral,← he]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_imp_of_ae_restrict unit_value] with x hx hy
  rw [hx hy,mul_one]
  rfl

theorem graph_positive (hp : 1 < p) {v : Pivot} (h : EllipticGraph p v unit) :
    ∀ᵐ x ∂Slide.segment, 0 < v x := by
  have h₀ := zero_lt_one.trans hp
  have hn : ∀ᵐ x ∂Slide.segment, x ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [h,raw_unit h₀,ae_restrict_mem measurableSet_Ioc,hn] with x he hh hx hn'
  have h₁ : x < 1 := hx.2.lt_of_ne hn'
  have h₂ : x^p < x^(p-1) := Real.rpow_lt_rpow_of_exponent_gt hx.1 h₁ (by linarith)
  rw [he,leftIntegral,leftIntegral,endpoint_unit h₀,hh]
  have hg := Real.Gamma_pos_of_pos h₀
  field_simp
  linarith

theorem graph_nonzero (hp : 1 < p) {v : Pivot} (h : EllipticGraph p v unit) : v ≠ 0 := by
  intro he
  have hh := graph_positive hp h
  rw [he] at hh
  have hv : ∀ᵐ _x ∂Slide.segment, False := by
    filter_upwards [hh,Lp.coeFn_zero ℝ 2 Slide.segment] with x hx hy
    exact hx.ne' hy
  rw [ae_iff,Slide.segment] at hv
  norm_num [Real.volume_Ioc] at hv

#print axioms graph_nonzero

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
