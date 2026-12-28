module

public import NonLocalLib.Application.H7FifthLift

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Complex coordinates constructed on the actual interval L² space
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


namespace SegmentL2

abbrev CSpace := Lp ℂ 2 Slide.segment
def re : CSpace →L[ℝ] Pivot := Complex.reCLM.compLpL 2 Slide.segment
def im : CSpace →L[ℝ] Pivot := Complex.imCLM.compLpL 2 Slide.segment
def embed : Pivot →L[ℝ] CSpace := Complex.ofRealCLM.compLpL 2 Slide.segment

theorem re_value (f : CSpace) : ∀ᵐ x ∂Slide.segment, re f x = (f x).re :=
  Complex.reCLM.coeFn_compLp f

theorem im_value (f : CSpace) : ∀ᵐ x ∂Slide.segment, im f x = (f x).im :=
  Complex.imCLM.coeFn_compLp f

theorem embed_value (f : Pivot) : ∀ᵐ x ∂Slide.segment, embed f x = (f x:ℂ) :=
  Complex.ofRealCLM.coeFn_compLp f

theorem re_embed (f : Pivot) : re (embed f) = f := by
  apply Lp.ext
  filter_upwards [re_value (embed f),embed_value f] with x hx hy
  rw [hx,hy,Complex.ofReal_re]

theorem im_embed (f : Pivot) : im (embed f) = 0 := by
  apply Lp.ext
  filter_upwards [im_value (embed f),embed_value f,Lp.coeFn_zero (E := ℝ) (p := 2)
    (μ := Slide.segment)] with x hx hy hz
  rw [hx,hy,Complex.ofReal_im,hz]
  rfl

theorem re_inner (f g : CSpace) :
    (inner ℂ f g).re = ⟪re f,re g⟫ + ⟪im f,im g⟫ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_add
    (L2.integrable_inner (𝕜 := ℝ) (re f) (re g)) (L2.integrable_inner (𝕜 := ℝ) (im f) (im g))]
  rw [← Complex.reCLM_apply]
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f g)]
  apply integral_congr_ae
  filter_upwards [re_value f,re_value g,im_value f,im_value g] with x h₁ h₂ h₃ h₄
  simp only [Real.inner_apply,h₁,h₂,h₃,h₄,Complex.reCLM_apply,RCLike.inner_apply (𝕜 := ℂ),
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem im_inner (f g : CSpace) :
    (inner ℂ f g).im = ⟪re f,im g⟫ - ⟪im f,re g⟫ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_sub
    (L2.integrable_inner (𝕜 := ℝ) (re f) (im g)) (L2.integrable_inner (𝕜 := ℝ) (im f) (re g))]
  rw [← Complex.imCLM_apply]
  rw [← Complex.imCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f g)]
  apply integral_congr_ae
  filter_upwards [re_value f,re_value g,im_value f,im_value g] with x h₁ h₂ h₃ h₄
  simp only [Real.inner_apply,h₁,h₂,h₃,h₄,Complex.imCLM_apply,RCLike.inner_apply (𝕜 := ℂ),
    Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

def coords (J : H ≃ₗᵢ[ℝ] Pivot) : Coordinates H CSpace where
  x := J.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom.comp re.toLinearMap.toAddMonoidHom
  y := J.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom.comp im.toLinearMap.toAddMonoidHom
  re f g := by
    change (inner ℂ f g).re = ⟪J.symm (re f),J.symm (re g)⟫ + ⟪J.symm (im f),J.symm (im g)⟫
    rw [J.symm.inner_map_map,J.symm.inner_map_map,re_inner]
  im f g := by
    change (inner ℂ f g).im = ⟪J.symm (re f),J.symm (im g)⟫ - ⟪J.symm (im f),J.symm (re g)⟫
    rw [J.symm.inner_map_map,J.symm.inner_map_map,im_inner]

def axis (J : H ≃ₗᵢ[ℝ] Pivot) : RealAxis (coords J) where
  lift v := embed (J v)
  re v := by
    change J.symm (re (embed (J v))) = v
    rw [re_embed,J.symm_apply_apply]
  im v := by
    change J.symm (im (embed (J v))) = 0
    rw [im_embed,map_zero]

#print axioms axis

end SegmentL2

end NonLocalLib.Application.H7.Fifth
