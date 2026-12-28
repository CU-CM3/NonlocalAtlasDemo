module

public import NonLocalLib.Application.H7FifthHistory

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Accretive Galerkin operators and both leading coefficients
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7Continue
open Real Filter Topology Set
open scoped RealInnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {α τ t s r p C D : ℝ} {n k m : ℕ}
  {A : E →ₗ[ℝ] E} {w x y : E} {U : ℕ → E}

def Accretive (A : E →ₗ[ℝ] E) : Prop := ∀ x, 0 ≤ ⟪A x,x⟫

def stepOp (A : E →ₗ[ℝ] E) (C s : ℝ) := C • (LinearMap.id : E →ₗ[ℝ] E) + s • A

theorem stepOp_value (x : E) : stepOp A C s x = C • x + s • A x := rfl

theorem Accretive.bound (ha : Accretive A) (hs : 0 ≤ s) (x : E) :
    C * ‖x‖ ≤ ‖stepOp A C s x‖ := by
  rcases (norm_nonneg x).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact norm_nonneg _
  apply (mul_le_mul_iff_left₀ h).mp
  rw [mul_assoc,← sq,← real_inner_self_eq_norm_sq]
  refine le_trans ?_ ((le_abs_self _).trans (abs_real_inner_le_norm (stepOp A C s x) x))
  rw [stepOp_value,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact le_add_of_nonneg_right (mul_nonneg hs (ha _))

theorem Accretive.distance (ha : Accretive A) (hs : 0 ≤ s) (x y : E) :
    C * ‖x-y‖ ≤ ‖(C • x + s • A x) - (C • y + s • A y)‖ := by
  simpa only [map_sub,stepOp_value] using ha.bound (C := C) hs (x-y)

theorem Accretive.bijective [FiniteDimensional ℝ E]
    (ha : Accretive A) (hs : 0 ≤ s) (hC : 0 < C) : Function.Bijective (stepOp A C s) := by
  have h : Function.Injective (stepOp A C s) := by
    intro x y hx
    have hh := ha.bound (C := C) hs (x-y)
    rw [map_sub,hx,sub_self,norm_zero] at hh
    by_contra hne
    exact (mul_pos hC (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).not_ge hh
  exact ⟨h,LinearMap.surjective_of_injective h⟩

#print axioms Accretive.bijective

end NonLocalLib.Application.H7.Fifth
