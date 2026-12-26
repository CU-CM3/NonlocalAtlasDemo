module

public import NonLocalLib.Application.H9ContinueResolvent
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# H9 · Holomorphy of the inverse from its graph equations

A may be an unbounded operator. Its graph records x and Ax
without an artificial bounded extension to the entire space.
On the resolvent set, an elementary bounded change of parameter
reduces holomorphy to analyticity of Banach-algebra inversion.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A : E → E → Prop} {s t : ℂ} {P Q : E →L[ℂ] E}

/-- The two inverse identities for (s−A)⁻¹. -/
structure Resolvent (A : E → E → Prop) (s : ℂ) (P : E →L[ℂ] E) : Prop where
  left : ∀ x y, A x y → P (s • x-y) = x
  right : ∀ y, A (P y) (s • P y-y)

/-- The factor carrying the shift from t to s. -/
def shift (s t : ℂ) (Q : E →L[ℂ] E) : E →L[ℂ] E := 1 + (s-t) • Q

theorem shift_apply (s t : ℂ) (Q : E →L[ℂ] E) (y : E) :
    shift s t Q y = y + (s-t) • Q y := rfl

theorem Resolvent.identity (hP : Resolvent A s P) (hQ : Resolvent A t Q) (y : E) :
    P (shift s t Q y) = Q y := by
  rw [shift_apply,show y+(s-t) • Q y = s • Q y-(t • Q y-y) by module]
  exact hP.left _ _ (hQ.right y)

theorem Resolvent.shift_mul (hP : Resolvent A s P) (hQ : Resolvent A t Q) :
    shift s t Q * shift t s P = 1 := by
  apply ContinuousLinearMap.ext
  intro y
  change shift s t Q (shift t s P y) = y
  rw [shift_apply,hQ.identity hP,shift_apply]
  module

theorem Resolvent.unit (hP : Resolvent A s P) (hQ : Resolvent A t Q) :
    IsUnit (shift s t Q) :=
  ⟨⟨shift s t Q,shift t s P,hP.shift_mul hQ,hQ.shift_mul hP⟩,rfl⟩

theorem Resolvent.recover (hP : Resolvent A s P) (hQ : Resolvent A t Q) :
    P = Q * Ring.inverse (shift s t Q) := by
  have he : P * shift s t Q = Q := ContinuousLinearMap.ext (hP.identity hQ)
  calc
    P = P * (shift s t Q * Ring.inverse (shift s t Q)) := by
      rw [Ring.mul_inverse_cancel _ (hP.unit hQ),mul_one]
    _ = Q * Ring.inverse (shift s t Q) := by rw [← mul_assoc,he]

theorem resolvent_holomorphic [CompleteSpace E] {d : ℂ → ℂ} {D : Set ℂ}
    {R : ℂ → E →L[ℂ] E} (hd : DifferentiableOn ℂ d D)
    (hR : ∀ z ∈ D, Resolvent A (d z) (R z)) : DifferentiableOn ℂ R D := by
  intro z hz
  let L := fun y => shift (d y) (d z) (R z)
  have hL : DifferentiableOn ℂ L D :=
    (differentiableOn_const _).fun_add ((hd.sub (differentiableOn_const _)).smul_const (R z))
  have hi := hL.inverse (fun y hy => (hR y hy).unit (hR z hz))
  have hp := ((differentiableOn_const (R z)).mul hi).congr
    (f₁ := R) (fun y hy => (hR y hy).recover (hR z hz))
  exact hp z hz

#print axioms resolvent_holomorphic

end NonLocalLib.Application.H9Continue
