module

public import NonLocalLib.Application.H7FifthContour
public import NonLocalLib.Application.H7FifthInitialization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Both one-sided data estimates for the explicit contour expression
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
variable {M J : ℂ → E} {μ : Measure ℝ}
open NonLocalLib.Kernel.SectorIntegral
open Direction Power UnitGrid
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}

/-- Real-axis embedding associated with complex coordinates. -/
structure RealAxis (Z : Coordinates H E) where
  lift : H → E
  re : ∀ v, Z.x (lift v) = v
  im : ∀ v, Z.y (lift v) = 0

namespace RealAxis

variable {Z : Coordinates H E} (A : RealAxis Z)

theorem norm_lift (v : H) : ‖A.lift v‖ = ‖v‖ := by
  have h := Z.size (A.lift v)
  rw [A.re,A.im,norm_zero,zero_pow (by norm_num : 2 ≠ 0),add_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem project (G : TrialSpace Y i V) (v : H) :
    inner ℂ (A.lift (G.embed (G.project v))) (A.lift v - A.lift (G.embed (G.project v))) = 0 := by
  apply Complex.ext
  · rw [Z.re,map_sub,map_sub,A.re,A.re,A.im,A.im,sub_self,inner_zero_left,add_zero,
      real_inner_comm,G.orthogonal,Complex.zero_re]
  · rw [Z.im,map_sub,map_sub,A.im,A.im,sub_self,inner_zero_right,inner_zero_left,
      sub_self,Complex.zero_im]

end RealAxis

variable [CompleteSpace H] [CompleteSpace E] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e : H}

-- claim: H7-t4-1@1
/-- The two rates for the explicitly calculated contour, with the actual
finite-dimensional projection. No resolvent, spectral, or path regularity
premises remain. The weak spatial realization and the identification of the
trajectories with these contours are separate questions. -/
theorem both_contours (hs : s ∈ Ioo (3/4:ℝ) 1)
    (O : Oriented a L Rgt s c F) (hc : 0 < c) (hf : 0 ≤ F) (J : Bounds a i B)
    (A : Reading L Rgt e) (A' : Reading Rgt L e)
    (sign : ∀ u, Rgt.d u = - L.d u)
    (lift : ∀ v, ⟪v,e⟫ = 0 → ∃ u, L.d u = v)
    (Z : Coordinates H E) (W : RealAxis Z) :
    ∃ θ C : ℝ, π/2 < θ ∧ θ < π ∧ 0 ≤ C ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {h : ℝ} (G G' : Uniform ι h)
      (V : Submodule ℝ X) (P : Response a i V) (_Q : Response a.flip i V)
      {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
      (D : TrialSpace Y i V) (T U : E →ₗ[ℂ] E) (t τ δ α : ℝ) (smooth : Bool) (v : H),
      G.Trial A V → G'.Trial A' V → Z.Extends T (i ∘ P.u) → Z.Extends U (i ∘ P.uh) →
      0 < α → α < 1 → 0 < τ → τ ≤ t → δ ≤ 1/2 →
      ‖contourError smooth α τ t (cutoffRadius τ θ) θ T U
        (W.lift v) (W.lift (D.embed (D.project v)))‖ ≤
      C*(τ*t^(sigma smooth α-1) + h^(2*s-1+δ)*t^(sigma smooth α-α))*‖v‖ := by
  have h₁ : 0 ≤ uniformCost s c F B :=
    spatialCost_nn ⟨by linarith [hs.1],hs.2⟩ hc hf (enlarge J s c F).nonneg
  have h₂ : 1 ≤ B^2 := by nlinarith [J.one]
  obtain ⟨d,θ,N⟩ := narrow_exists h₂
  obtain ⟨b,hb,clk⟩ := clock_bound
  refine ⟨θ,_,N.angle,N.limit,contour_nonneg N hb (uniformCost s c F B),?_⟩
  intro ι _ _ h G G' V P Q Y _ _ _ D T U t τ δ α smooth v
    trial dual X₁ X₂ ha ha' ht hτ hd
  have z := inverse_error hs O hc hf J A A' sign lift G G' trial dual P Q hd
  have w := Z.angles J X₁ X₂
  have p : 0 ≤ h^(2*s-1+δ) := Real.rpow_nonneg G.size.1.le _
  simpa only [W.norm_lift] using contour_estimate N hb clk h₁ ha ha' ht hτ p w.1 w.2
    (Z.transfer X₁ X₂ (mul_nonneg h₁ p) z) (W.project D v) smooth

#print axioms RealAxis.project
#print axioms both_contours

end NonLocalLib.Application.H7.Fifth
