module

public import NonLocalLib.Application.H7FifthBeta

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Pointwise left fractional integral and the endpoint correction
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


def rawIntegral (p : ℝ) (f : Pivot) (x : ℝ) := ∫ y in (0:ℝ)..x, (x-y)^(p-1) * f y

def leftIntegral (p : ℝ) (f : Pivot) (x : ℝ) := rawIntegral p f x / Real.Gamma p

theorem left_value (hp : 0 < p) (f : Pivot) :
    ∀ᵐ x ∂Slide.segment, forward.potential p f x = rawIntegral p f x := by
  have h : ∀ᵐ x ∂Slide.segment,
      forward.potential p f x = ∫ y, Energy.lag p x y * f y ∂Slide.segment :=
    Energy.read (reader baseL baseR rfl rfl rfl) hp f
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with x he hx
  rw [he,Energy.lag_apply p _ hx,rawIntegral]
  have e := intervalIntegral.integral_comp_sub_left
    (a := (0:ℝ)) (b := x) (fun t => Slide.kernel p t * f (x-t)) x
  simp only [sub_zero,sub_self,sub_sub_cancel] at e
  exact e.symm

theorem right_one (hp : 0 < p) :
    ∀ᵐ x ∂Slide.segment, backward.potential p unit x = (1-x)^p/p := by
  have h : ∀ᵐ x ∂Slide.segment, mirror (backward.potential p unit) x = x^p/p :=
    (reverseReader baseL baseR rfl rfl rfl).read_constant hp
  have he := reflection_preserves.quasiMeasurePreserving.ae h
  filter_upwards [he,mirror_value (mirror (backward.potential p unit))] with x hs ht
  have hv : mirror (mirror (backward.potential p unit)) = backward.potential p unit :=
    reflected_twice _
  rw [hv] at ht
  exact ht.trans hs

theorem left_one (hp : 0 < p) :
    ∀ᵐ x ∂Slide.segment, forward.potential p unit x = x^p/p :=
  (reader baseL baseR rfl rfl rfl).read_constant hp

theorem coefficient_formula (hp : 0 < p) (f : Pivot) :
    Power.coeff forward p unit f = rawIntegral (p+1) f 1 := by
  rw [Power.coeff,forward.pairing paired hp,L2.inner_def,← integral_const_mul,rawIntegral,
    intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [right_one hp] with x hx
  rw [Real.inner_apply,hx,add_sub_cancel_right]
  field_simp

#print axioms left_value
#print axioms coefficient_formula

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
