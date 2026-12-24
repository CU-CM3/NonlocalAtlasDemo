module

public import NonLocalLib.Kernel.Variational
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# I1 · Parameter identification, arXiv:1310.2558v2

The constants in the continuous estimates are expressed using the common
coercivity bound and the dual load norm. The coefficient discrepancy is
represented by a bound on the difference of the two forms.
-/

public section

namespace NonLocalLib.Application.I1

open NonLocalLib.Kernel.Variational

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section State

variable [CompleteSpace E]

-- claim: I1-result-2@1
/-- Lemma 3.1, (18)–(19), p. 6. Bound the difference of two constructed
states with one common load. For the nonlocal equation the form discrepancy
δ must be controlled by the coefficient sup norm using the weighted Green
identity. Uniform coercivity and that discrepancy estimate are inputs. -/
theorem stateSensitivity (A B : E →L[ℝ] E →L[ℝ] ℝ)
    (hA : IsCoercive A) (hB : IsCoercive B) (f : StrongDual ℝ E)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ)
    (lowerA : ∀ v, c * ‖v‖ ^ 2 ≤ A v v) (lowerB : ∀ v, c * ‖v‖ ^ 2 ≤ B v v)
    (change : ∀ u v, |A u v - B u v| ≤ δ * ‖u‖ * ‖v‖) :
    ‖solve A hA f - solve B hB f‖ ≤ ‖f‖ / c ^ 2 * δ := by
  let u := solve A hA f
  have residual : ‖B u - f‖ ≤ δ * ‖u‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hδ (norm_nonneg _))
    intro v
    change ‖B u v - f v‖ ≤ _
    rw [Real.norm_eq_abs, abs_sub_comm, ← solve_apply A hA f v]
    exact change u v
  calc
    _ ≤ ‖B u - f‖ / c := residual_bound B hB f u hc lowerB
    _ ≤ (δ * (‖f‖ / c)) / c := div_le_div_of_nonneg_right
      (residual.trans (mul_le_mul_of_nonneg_left (solve_norm_le A hA f hc lowerA) hδ)) hc.le
    _ = _ := by ring

#print axioms stateSensitivity

-- claim: I1-result-3@1
/-- Equations (28)–(29b), pp. 7–8. Differentiate the Lagrangian along
affine state variations and identify the adjoint with the unique solution
for the tracking residual. Symmetry and stationarity in every state
direction are assumed. The multiplier rule and coefficient conditions
are separate from this adjoint calculation. -/
theorem trackingAdjoint [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : E →L[ℝ] H) (A : E →L[ℝ] E →L[ℝ] ℝ) (hA : IsCoercive A)
    (symm : ∀ v w, A v w = A w v) (f : StrongDual ℝ E) (u p : E) (target : H)
    (stationary : ∀ v, HasDerivAt (fun t : ℝ =>
      ‖J u + t • J v - target‖ ^ 2 / 2 - (A u p + t * A v p - f p)) 0 0) :
    (∀ v, A p v = inner ℝ (J u - target) (J v)) ∧
    p = solve A hA (pivotLoad J (J u - target)) := by
  have weak (v : E) : A p v = inner ℝ (J u - target) (J v) := by
    have path : HasDerivAt (fun t : ℝ => J u + t • J v - target) (J v) 0 := by
      simpa only [one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const (J v)).const_add (J u)).sub_const target
    have lin := (((hasDerivAt_id' (0 : ℝ)).mul_const (A v p)).const_add (A u p)).sub_const (f p)
    have value := ((path.norm_sq.div_const 2).sub lin).unique (stationary v)
    simp only [zero_smul, add_zero, one_mul] at value
    rw [symm p v]
    linarith only [value]
  exact ⟨weak, eq_solve A hA _ weak⟩

#print axioms trackingAdjoint

end State

-- claim: I1-result-4@1
/-- Lemma 4.1, (40), pp. 9–10. Test with the discrepancy between the
discrete state and the projected optimal state. Separate coefficient error
δ and projection error in the energy norm. The projected coefficient must
remain admissible, and the required form estimates are inputs. -/
theorem projectedCoefficient (A B : E →L[ℝ] E →L[ℝ] ℝ) (f : StrongDual ℝ E)
    (W : Submodule ℝ E) (u uh v : E) (state : ∀ w, A u w = f w)
    (conforming : uh ∈ W) (discrete : ∀ w ∈ W, B uh w = f w) (projected : v ∈ W)
    {c M δ : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (lower : ∀ w, c * ‖w‖ ^ 2 ≤ B w w)
    (upper : ∀ x y, |B x y| ≤ M * ‖x‖ * ‖y‖)
    (change : ∀ x y, |A x y - B x y| ≤ δ * ‖x‖ * ‖y‖) :
    ‖uh - v‖ ≤ (δ * ‖u‖ + M * ‖u - v‖) / c := by
  let e := uh - v
  have eq : B e e = A u e - B u e + B (u - v) e := by
    change B (uh - v) e = _
    rw [map_sub B uh v, map_sub B u v]
    change B uh e - B v e = A u e - B u e + (B u e - B v e)
    rw [discrete e (W.sub_mem conforming projected), state]
    ring
  apply norm_le_div_of_energy _ hc
    (add_nonneg (mul_nonneg hδ (norm_nonneg _)) (mul_nonneg hM (norm_nonneg _)))
  refine (lower e).trans ?_
  rw [eq, add_mul]
  exact add_le_add ((le_abs_self _).trans (change _ _)) ((le_abs_self _).trans (upper _ _))

#print axioms projectedCoefficient

end NonLocalLib.Application.I1
