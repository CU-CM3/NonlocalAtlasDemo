module

public import NonLocalLib.Application.H7FifthLift
public import NonLocalLib.Application.H7FifthConvolution

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Identification of the discrete decrement in both initial-data regimes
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
open NonLocalLib.Application
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E} {P : Response a i V}

namespace RealAxis
variable (W : RealAxis Z) (D : TrialSpace Y i V) (J : Bounds a i B)
  (h : Z.Extends U (i ∘ P.uh))

include J h

theorem inverse_right (x : Y) :
    U (W.trial D (D.discrete a x)) = W.trial D x := by
  have h₀ : (i ∘ P.uh) 0 = 0 := by
    rw [Function.comp_apply,TrialSpace.response_zero J P,map_zero]
  change U (W.lift (D.embed _)) = W.lift (D.embed _)
  rw [W.extends_real h h₀,Function.comp_apply,D.response_right J,D.same]

theorem inverse_project (v : H) :
    U (W.lift (D.embed (D.project v))) = U (W.lift v) := by
  have h₀ : (i ∘ P.uh) 0 = 0 := by
    rw [Function.comp_apply,TrialSpace.response_zero J P,map_zero]
  rw [W.extends_real h h₀,W.extends_real h h₀,Function.comp_apply,Function.comp_apply,
    D.response_project J]

theorem inverse_ritz (v : H) :
    U (W.lift (D.embed (D.project v))) = W.trial D (D.ritz J (P.u v)) := by
  have he := W.inverse_right D J h (D.ritz J (P.u v))
  rw [D.strong_data J (P.weak v)] at he
  exact he

def initial (D : TrialSpace Y i V) (J : Bounds a i B) (P : Response a i V)
    (smooth : Bool) (v : H) :=
  if smooth then D.ritz J (P.u v) else D.project v

theorem time_initial (smooth : Bool) (v : H) :
    timeTerm smooth U (W.lift (D.embed (D.project v))) =
      W.trial D (initial D J P smooth v) := by
  cases smooth
  · rfl
  · exact W.inverse_ritz D J h v

variable [CompleteSpace E] {δ : ℝ} {n : ℕ} {Xh : ℕ → Y}

-- claim: H7-t4-1@1
/-- The finite contour gives the actual change of the real Galerkin sequence
for the L1 rows of (1.3), with either initial-data rule. -/
theorem discrete_identity (A : Narrow K d θ) (a₀ : Sector τ δ R θ)
    (ha : 0 < α) (ha' : α < 1) (Q : Sectorial U K) {v : H} {smooth : Bool}
    (hi : Xh 0 = initial D J P smooth v)
    (hr : D.weakRows a (H7Continue.b α 0) α τ n Xh) :
    W.trial D (Xh 0-Xh n) =
      finiteContour ((n:ℝ)*τ) δ R θ (discreteTime smooth τ (spectrum α τ) U
        (resolve U (W.lift (D.embed (D.project v))))) := by
  have hd := to_difference a₀.step (W.trial D) (W.inverse_right D J h) (D.weak_iff.mp hr)
  have he : W.trial D (Xh 0) = timeTerm smooth U (W.lift (D.embed (D.project v))) := by
    rw [hi,W.time_initial D J h]
  rw [he] at hd
  exact difference_inversion A a₀ ha ha' Q hd

#print axioms discrete_identity

end RealAxis

end NonLocalLib.Application.H7.Fifth
