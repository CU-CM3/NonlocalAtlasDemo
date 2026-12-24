module

public import NonLocalLib.Application.I7Estimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# I7 · Variational control discretization

D'Elia, Glusa and Otárola, arXiv:1810.04262v1, Theorem 9.
The source f is kept in the affine state map. Only its linear
part is used to test differences of the discrete outputs.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I7Semidiscrete

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- claim: I7-result-1@2
/-- The variational branch, Theorem 9, (38)–(40). Test the two
optimality inequalities against each other's controls, separate the
fixed-input error, and retain the nonnegative state response. A
discrete symmetric solution map and fixed-input state and adjoint
error estimates are inputs. The mesh and Sobolev estimates are
external. For the fully discrete branch see I7Estimates.quasiUniform. -/
theorem variational (T : H →L[ℝ] H) (symm : T.IsSymmetric)
    (f target u z w p : H) {α A B L : ℝ}
    (ha : 0 < α) (hl : ‖T‖ ≤ L)
    (first : 0 ≤ ⟪p + α • z, w - z⟫)
    (second : 0 ≤ ⟪T (T (f + w) - target) + α • w, z - w⟫)
    (state : ‖T (f + z) - u‖ ≤ B)
    (adj : ‖p - T (u - target)‖ ≤ A) :
    α * ‖w - z‖^2 + ‖T (w - z)‖^2 ≤ (A + L*B) * ‖w - z‖ ∧
      ‖w - z‖ ≤ (A + L*B) / α := by
  let e := w - z
  let r := (p - T (u - target)) + T (u - T (f + z))
  have hL := (norm_nonneg T).trans hl
  have hr : ‖r‖ ≤ A + L*B := by
    apply (norm_add_le _ _).trans
    apply add_le_add adj
    apply (T.le_opNorm _).trans
    exact mul_le_mul hl ((norm_sub_rev _ _).trans_le state) (norm_nonneg _) hL
  have hsum : 0 ≤ ⟪(p + α • z) - (T (T (f+w)-target) + α • w), e⟫ := by
    rw [inner_sub_left]
    rw [← neg_sub w z, inner_neg_right] at second
    exact sub_nonneg.mpr ((neg_nonneg.mp second).trans first)
  have hid : (p + α • z) - (T (T (f+w)-target) + α • w) =
      r - T (T e) - α • e := by
    unfold r e
    simp only [map_add, map_sub, smul_sub]
    abel
  rw [hid, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    show ⟪T (T e), e⟫ = ⟪T e, T e⟫ from symm (T e) e, real_inner_self_eq_norm_sq] at hsum
  have hinner := (real_inner_le_norm r e).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg e))
  have hi : α * ‖e‖^2 + ‖T e‖^2 ≤ (A+L*B)*‖e‖ := by linarith only [hsum,hinner]
  refine ⟨hi, ?_⟩
  change ‖e‖ ≤ _
  rw [le_div_iff₀ ha]
  rcases (norm_nonneg e).eq_or_lt with he | he
  · rw [← he, zero_mul]
    exact (norm_nonneg _).trans hr
  · apply le_of_mul_le_mul_right _ he
    linarith only [hi, sq_nonneg ‖T e‖]
#print axioms variational

end NonLocalLib.Application.I7Semidiscrete
