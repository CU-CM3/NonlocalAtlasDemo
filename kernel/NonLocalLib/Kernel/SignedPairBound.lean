module

public import NonLocalLib.Kernel.Variational
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Realizing a signed pairing from a two-square estimate

Rescaling the two arguments in opposite roles gives the product bound.
No positivity of the form is needed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.SignedPairBound

open scoped RealInnerProductSpace Classical

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem continuous_pair (f : X → X → ℝ)
    (add : ∀ x y z, f (x+y) z = f x z + f y z)
    (hom : ∀ (t : ℝ) x y, f (t • x) y = t * f x y)
    (symm : ∀ x y, f x y = f y x)
    (C : ℝ) (hb : ∀ x y, |f x y| ≤ C * (‖x‖^2 + ‖y‖^2)) :
    ∃ B : X →L[ℝ] X →L[ℝ] ℝ, ∀ x y, B x y = f x y := by
  let b : X →ₗ[ℝ] X →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ f add hom
    (fun u v w => by rw [symm,add,symm v,symm w])
    (fun t u v => by rw [symm,hom,symm v]; rfl)
  have h (u v : X) : ‖b u v‖ ≤ 2*C * ‖u‖ * ‖v‖ := by
    by_cases a : u = 0
    · simp [a]
    by_cases d : v = 0
    · simp [d]
    have e : |b (‖v‖ • u) (‖u‖ • v)| ≤ C * (‖‖v‖ • u‖^2 + ‖‖u‖ • v‖^2) := hb _ _
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,norm_smul,Real.norm_eq_abs,
      abs_mul,abs_norm] at e
    rw [Real.norm_eq_abs]
    apply le_of_mul_le_mul_left _ (show 0 < ‖u‖*‖v‖ by positivity)
    linarith only [e]
  exact ⟨b.mkContinuous₂ _ h,fun _ _ => rfl⟩

end NonLocalLib.Kernel.SignedPairBound
