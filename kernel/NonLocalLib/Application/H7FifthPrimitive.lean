module

public import NonLocalLib.Application.H7FifthTimeAbel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The primitive of the continuous trajectory from the complementary convolution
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


theorem raw_scale (p : ℝ) (x : ℝ → Pivot) (t : ℝ) (ht : 0 < t) :
    realFractional p x t = (Real.Gamma p)⁻¹ • raw p x t := by
  rw [realFractional,raw,intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo,
    ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r _
  simp only [Slide.kernel,div_eq_mul_inv,mul_smul]
  exact smul_comm _ _ _

theorem time_primitive (hp : 0 < p) (hq : 0 < q) (he : p+q=1)
    {x : ℝ → Pivot} (hx : Continuous x) (ht : 0 < t) :
    realFractional p (realFractional q x) t = ∫ r in (0:ℝ)..t, x r := by
  have h : raw p (realFractional q x) t = (Real.Gamma q)⁻¹ • raw p (raw q x) t := by
    rw [raw,raw,intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only
    rw [raw_scale q x _ (sub_pos.mpr hr.2)]
    exact smul_comm _ _ _
  have hi : raw 1 x t = ∫ r in (0:ℝ)..t, x r := by
    simp only [raw,Slide.kernel,sub_self,Real.rpow_zero,one_smul]
    rw [intervalIntegral.integral_comp_sub_left,sub_zero,sub_self]
  rw [raw_scale p _ _ ht,h,raw_time hp hq he hx ht,hi,beta_exact hp hq,he,Real.Gamma_one,
    div_one,smul_smul,smul_smul]
  have hp' := (Real.Gamma_pos_of_pos hp).ne'
  have hq' := (Real.Gamma_pos_of_pos hq).ne'
  rw [show (Real.Gamma p)⁻¹ * (Real.Gamma q)⁻¹ * (Real.Gamma p * Real.Gamma q) = 1
    by field_simp,one_smul]

#print axioms time_primitive

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
