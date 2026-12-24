module
public import NonLocalLib.Kernel.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# C7 · A projected bond model with skew coupling

A pinned system has a family of scalar elongations. The lower frame
bound below is a discrete counterpart of a Poincaré–Korn inequality.
It allows joint coercivity even when each single bond is degenerate.
-/
@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7Bonds

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [Fintype ι]

-- claim: C7-result-1@1
/-- Well-posedness branch of the abstract. Positive interaction
strengths and a lower frame bound suffice for existence, uniqueness
and data stability under any bounded skew perturbation. This model
does not give the paper's kernel hypotheses or interior regularity. -/
theorem pinned (B A : E →L[ℝ] E →L[ℝ] ℝ) (D : ι → E →L[ℝ] ℝ)
    (w : ι → ℝ) {m c : ℝ} (hm : 0 < m) (hc : 0 < c)
    (weight : ∀ i, m ≤ w i)
    (frame : ∀ x, c * ‖x‖ ^ 2 ≤ ∑ i, D i x ^ 2)
    (form : ∀ x y, B x y = (∑ i, w i * (D i x * D i y)) + A x y - A y x) :
    (∀ f : StrongDual ℝ E, ∃! u : E, ∀ v : E, B u v = f v) ∧
    (∀ x y : E, m * c * ‖x - y‖ ≤ ‖B x - B y‖) := by
  have energy (x : E) : m * c * ‖x‖ ^ 2 ≤ B x x := by
    rw [form, add_sub_cancel_right, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (frame x) hm.le).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (weight i) (sq_nonneg _)
  have hB : IsCoercive B := by
    refine ⟨m * c, mul_pos hm hc, fun x => ?_⟩
    rw [mul_assoc, ← sq]
    exact energy x
  refine ⟨fun f => NonLocalLib.Kernel.Variational.existsUnique B hB f, ?_⟩
  intro x y
  rw [← map_sub]
  by_cases h : x - y = 0
  · rw [h, norm_zero, mul_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  rw [mul_assoc, ← sq]
  exact (energy _).trans ((le_abs_self _).trans ((B (x - y)).le_opNorm (x - y)))

#print axioms pinned

end NonLocalLib.Application.C7Bonds
