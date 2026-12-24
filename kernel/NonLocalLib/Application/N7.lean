module

public import NonLocalLib.Kernel.Variational
import Mathlib.Tactic.Ring

/-!
# N7 · Du and Yin, arXiv:1902.08965v1

The constants in these estimates apply at a fixed kernel. The continuous
variational equations must be checked for the trial spaces in use.
-/

public section

namespace NonLocalLib.Application.N7

open NonLocalLib.Kernel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F]

-- claim: N7-result-3@1
/-- Theorem 4.3, (4.6), p. 12. Combine Céa's bound, the discrete inverse
estimate and two interpolation bounds to prove the weighted error estimate.
S represents the sum of three piecewise regularity norms. The aligned mesh
estimates, coercivity and the exact variational equations are hypotheses. -/
theorem alignedMesh (a : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (rhs : E → ℝ) (d : E → F)
    (u uh v : E) (W : Submodule ℝ E) {c M h S C₀ C₁ Cinv : ℝ}
    (hc : 0 < c) (hM : 0 < M) (hh : 0 < h) (hi : 0 ≤ Cinv)
    (coercive : ∀ x, c * ‖x‖ ^ 2 ≤ a x x)
    (bounded : ∀ x y, |a x y| ≤ M * ‖x‖ * ‖y‖)
    (exactEq : ∀ w, a u w = rhs w) (conforming : uh ∈ W)
    (discreteEq : ∀ w ∈ W, a uh w = rhs w)
    (inverse : ∀ x ∈ W, ∀ y ∈ W, h * ‖d x - d y‖ ≤ Cinv * ‖x - y‖)
    (hv : v ∈ W) (interp : ‖v - u‖ ≤ C₀ * h ^ 2 * S)
    (deriv : ‖d v - d u‖ ≤ C₁ * h * S) :
    ‖uh - u‖ + h * ‖d uh - d u‖ ≤
      (M / c * C₀ + Cinv * (M / c * C₀ + C₀) + C₁) * h ^ 2 * S := by
  have err := (Variational.cea a rhs u uh W c M hc hM coercive bounded exactEq
    conforming discreteEq v hv).trans (mul_le_mul_of_nonneg_left interp (div_pos hM hc).le)
  have cmp : ‖uh - v‖ ≤ ‖uh - u‖ + ‖v - u‖ := by
    rw [norm_sub_rev v]
    simpa only [dist_eq_norm] using dist_triangle uh u v
  have dcmp : ‖d uh - d u‖ ≤ ‖d uh - d v‖ + ‖d v - d u‖ := by
    simpa only [dist_eq_norm] using dist_triangle (d uh) (d v) (d u)
  have disc := (inverse uh conforming v hv).trans
    (mul_le_mul_of_nonneg_left (cmp.trans (add_le_add err interp)) hi)
  have grad := mul_le_mul_of_nonneg_left dcmp hh.le
  rw [mul_add] at grad
  exact (add_le_add err (grad.trans (add_le_add disc
    (mul_le_mul_of_nonneg_left deriv hh.le)))).trans_eq (by ring)

#print axioms alignedMesh

-- claim: N7-result-4@1
/-- Theorem 4.5 and Remark 4.2, p. 13. Construct the stiffness operator in
Hilbert coefficient coordinates. The common positive mesh factor cancels
from the product of its norm and inverse norm. Taking Euclidean coordinates
and the mesh factor h^d gives the spectral condition estimate, subject to
the two nodal norm comparisons and fixed-kernel form bounds below. -/
theorem conditionNumber [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : F →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) {a b m M t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hM : 0 < M) (ht : 0 < t)
    (coercive : ∀ x, a * ‖x‖ ^ 2 ≤ B x x)
    (bounded : ∀ x y, |B x y| ≤ b * ‖x‖ * ‖y‖)
    (nodalLower : ∀ v, m * t * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2)
    (nodalUpper : ∀ v, ‖A v‖ ^ 2 ≤ M * t * ‖v‖ ^ 2) :
    ∃ T : F ≃L[ℝ] F, (∀ v w, inner ℝ (T v) w = B (A v) (A w)) ∧
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤ b * M / (a * m) := by
  let G := B.bilinearComp A A
  have cpos := mul_pos (mul_pos ha hm) ht
  have bpos := mul_pos (mul_pos hb hM) ht
  have lower (v : F) : a * m * t * ‖v‖ ^ 2 ≤ G v v := by
    calc
      _ = a * (m * t * ‖v‖ ^ 2) := by ring
      _ ≤ a * ‖A v‖ ^ 2 := mul_le_mul_of_nonneg_left (nodalLower v) ha.le
      _ ≤ _ := coercive (A v)
  have hG : IsCoercive G := by
    refine ⟨_, cpos, fun v => ?_⟩
    rw [mul_assoc, ← sq]
    exact lower v
  let T := hG.continuousLinearEquivOfBilin
  have rep (v w : F) : inner ℝ (T v) w = B (A v) (A w) :=
    hG.continuousLinearEquivOfBilin_apply v w
  refine ⟨T, rep, ?_⟩
  have coord (v : F) : ‖A v‖ ≤ Real.sqrt (M * t) * ‖v‖ := by
    have h := Real.sqrt_le_sqrt (nodalUpper v)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (mul_pos hM ht).le,
      Real.sqrt_sq (norm_nonneg _)] at h
  have upper : ‖T.toContinuousLinearMap‖ ≤ b * M * t := by
    apply ContinuousLinearMap.opNorm_le_bound _ bpos.le
    intro v
    change ‖T v‖ ≤ _
    by_cases hz : T v = 0
    · rw [hz, norm_zero]
      exact mul_nonneg bpos.le (norm_nonneg _)
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    calc
      ‖T v‖ * ‖T v‖ = inner ℝ (T v) (T v) := by rw [real_inner_self_eq_norm_sq, sq]
      _ = B (A v) (A (T v)) := rep _ _
      _ ≤ b * ‖A v‖ * ‖A (T v)‖ := (le_abs_self _).trans (bounded _ _)
      _ ≤ b * (Real.sqrt (M * t) * ‖v‖) * (Real.sqrt (M * t) * ‖T v‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (coord v) hb.le) (coord (T v))
          (norm_nonneg _) (mul_nonneg hb.le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
      _ = b * (Real.sqrt (M * t)) ^ 2 * ‖v‖ * ‖T v‖ := by ring
      _ = _ := by rw [Real.sq_sqrt (mul_pos hM ht).le]; ring
  have inv : ‖T.symm.toContinuousLinearMap‖ ≤ 1 / (a * m * t) := by
    apply Variational.inverse_bound _ (fun v w => G v w) cpos (fun f => lower _)
    intro f
    change G (T.symm f) (T.symm f) = inner ℝ f (T.symm f)
    exact (rep _ _).symm.trans (by rw [T.apply_symm_apply])
  calc
    _ ≤ b * M * t * (1 / (a * m * t)) := mul_le_mul upper inv (norm_nonneg _) bpos.le
    _ = _ := by rw [← mul_div_assoc, mul_one, mul_div_mul_right _ _ ht.ne']

#print axioms conditionNumber

end NonLocalLib.Application.N7
