module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Linarith

/-!
# Dense range from a uniform angle test

If every vector in a dense test set admits an element of the target subspace with controlled norm and coercive pairing, no nonzero vector can annihilate the target. Neither a linear choice nor a spectral gap on the ambient space is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.AngleRange

open Set
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem dense {V : Set H} {c b : ℝ} (S : Submodule ℝ H)
    (hc : 0 ≤ c) (hd : Dense V)
    (h : ∀ x ∈ V, ∃ y ∈ S, ‖x‖^2 ≤ c * ⟪y,x⟫ ∧ ‖y‖ ≤ b*‖x‖) :
    Dense (S : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro z hz
  have hs : IsClosed {x : H | ‖x‖^2 ≤ c * (b*‖x‖*‖x-z‖)} :=
    isClosed_le (continuous_id.norm.pow 2) (continuous_const.mul
      ((continuous_const.mul continuous_id.norm).mul (continuous_id.sub continuous_const).norm))
  have he : ‖z‖^2 ≤ c * (b*‖z‖*‖z-z‖) := by
    apply closure_minimal _ hs (hd z)
    intro x hx
    obtain ⟨y,hy,hl,hu⟩ := h x hx
    have hi : ⟪y,x-z⟫ = ⟪y,x⟫ := by rw [inner_sub_right,hz y hy,sub_zero]
    exact hl.trans (mul_le_mul_of_nonneg_left (hi.ge.trans
      ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hu (norm_nonneg _))))) hc)
  rw [sub_self,norm_zero,mul_zero,mul_zero] at he
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])

#print axioms dense

end NonLocalLib.Kernel.AngleRange
