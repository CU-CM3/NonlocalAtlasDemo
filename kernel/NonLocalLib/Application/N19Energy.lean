module

public import NonLocalLib.Application.N19Global
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Traces of zero-extended Galerkin functions and the energy error. -/

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Extension
open NonLocalLib.Application.N10.Cylinder

variable {E X H G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {μ : Measure ℝ} {Y k B d ε : ℝ}

lemma best (S : Slices E X H G μ Y k) (f : G →L[ℝ] ℝ) (u V : E)
    (full : ∀ w, ⟪u,w⟫ = d * f (S.tr w))
    (A : Submodule ℝ E) (hV : V ∈ A)
    (discrete : ∀ w ∈ A, ⟪V,w⟫ = d * f (S.tr w)) (W : E) (hW : W ∈ A) :
    ‖u-V‖ ≤ ‖u-W‖ := by
  have h : ⟪u-V,V-W⟫ = 0 := by
    rw [inner_sub_left,full,discrete _ (A.sub_mem hV hW),sub_self]
  have q := norm_add_sq_real (u - V) (V - W)
  rw [h,sub_add_sub_cancel] at q
  nlinarith only [q,sq_nonneg ‖V-W‖,norm_nonneg (u-W)]

lemma traceError (S : Slices E X H G μ Y k) (trace : ‖S.tr‖ ≤ B)
    (u V : E) : ‖S.tr u - S.tr V‖ ≤ B * ‖u-V‖ := by
  rw [← map_sub]
  exact (S.tr.le_opNorm _).trans (mul_le_mul_of_nonneg_right trace (norm_nonneg _))

-- claim: N19-t4-1@1
/-- Theorem 4.1, including the required choice of Y, and the exact
best-approximation estimate in the zero-extended trial space. -/
theorem decomposition (hk : 0 < k) (hd : 0 < d) (hb : 0 < B)
    (he : 0 < ε) (hy : max (height k B d ε) 1 ≤ Y)
    (S : Slices E X H G μ Y k) (trace : ‖S.tr‖ ≤ B)
    (f : G →L[ℝ] ℝ) (u v V : E) (member : v ∈ S.M)
    (full : ∀ w, ⟪u,w⟫ = d * f (S.tr w))
    (truncated : ∀ w ∈ S.M, ⟪v,w⟫ = d * f (S.tr w))
    (A : Submodule ℝ E) (sub : A ≤ S.M) (hV : V ∈ A)
    (discrete : ∀ w ∈ A, ⟪V,w⟫ = d * f (S.tr w)) :
    ‖S.tr u - S.tr V‖ ≤ B * ‖u-V‖ ∧
    ‖u-V‖ ≤ ε * ‖f‖ + ‖v-V‖ ∧
    ∀ W ∈ A, ‖v-V‖ ≤ ‖v-W‖ := by
  have h := (globalError hk hd hb (le_trans (le_max_right _ _) hy) S trace f u v
    member full truncated).2 ε he (le_trans (le_max_left _ _) hy)
  refine ⟨traceError S trace u V,(norm_sub_le_norm_sub_add_norm_sub u v V).trans
    (add_le_add_left h _),?_⟩
  intro W hW
  have orth : ⟪v-V,V-W⟫ = 0 := by
    have m := A.sub_mem hV hW
    rw [inner_sub_left,truncated _ (sub m),discrete _ m,sub_self]
  have q := norm_add_sq_real (v - V) (V - W)
  rw [orth,sub_add_sub_cancel] at q
  nlinarith only [q,sq_nonneg ‖V-W‖,norm_nonneg (v-W)]

#print axioms decomposition
end NonLocalLib.Application.N19.Extension
