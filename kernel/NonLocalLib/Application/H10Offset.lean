module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H10 · Offset testing without division by a weight difference

Related model of Lemma 4.1 and Theorem 4.2 in arXiv:1803.09879v3,
PDF pp. 15–16. The retrieved and indexed files differ in checksum.
Time indices are zero based. The latest step goes from n to n+1.
-/

public section
namespace NonLocalLib.Application.H10Offset
open Finset
open scoped RealInnerProductSpace

variable {n : ℕ} {A : ℕ → ℝ} {θ a b : ℝ}

/-- A monotone row applied to increments of nonnegative numbers.
Use b = 0 for an empty row and b = A (n−1) otherwise. -/
theorem history_upper (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ha : ∀ i < n, 0 ≤ A i) (hm : ∀ i < n, ∀ j < i, A j ≤ A i)
    (hb : 0 ≤ b) (h : ∀ i < n, A i ≤ b) :
    (∑ i ∈ range n, A i * (d (i+1)-d i)) ≤ b * d n := by
  induction n generalizing b with
  | zero => simpa using mul_nonneg hb (hd 0)
  | succ n ih =>
    have hx := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi))
      (fun i hi => hm i (Nat.lt_succ_of_lt hi)) (ha n (by omega)) (hm n (by omega))
    rw [sum_range_succ]
    linarith [mul_le_mul_of_nonneg_right (h n (by omega)) (hd (n+1))]

/-- From θ(2a−b) ≤ a−b obtain a bound on the two squared distances
to the offset. The case of equal successive weights is included. -/
theorem offset_bound (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a)
    (hθ : 0 ≤ θ) (ho : θ*(2*a-b) ≤ a-b) :
    a * θ^2 ≤ (a-b) * (1-θ)^2 := by
  have ht : θ ≤ 1/2 := by
    apply (mul_le_mul_iff_left₀ (show 0 < 2*a-b by linarith)).mp
    linarith
  have h : a * θ ≤ (a-b)*(1-θ) := by linarith
  linarith [mul_le_mul_of_nonneg_right h hθ,
    mul_le_mul_of_nonneg_left (show θ ≤ 1-θ by linarith)
      (mul_nonneg (sub_nonneg.mpr hba) (show 0 ≤ 1-θ by linarith))]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- claim: H10-t4-2@1
/-- Model of the full one-step estimate. Write b for the previous
weight, or zero at the first step. The offset restriction is
cross-multiplied so that a zero weight gap is allowed. Assume the
single tested Galerkin equation, with B the value of its bilinear
form at the offset and κ a lower-bound shift. Derive the energy
inequality directly from monotonicity and Hilbert geometry. -/
theorem energy (v : ℕ → E) (f : E) {κ B : ℝ}
    (ha : ∀ i < n, 0 ≤ A i) (hm : ∀ i < n, ∀ j < i, A j ≤ A i)
    (hb : 0 ≤ b) (h : ∀ i < n, A i ≤ b)
    (hl : 0 < A n) (hba : b ≤ A n)
    (hθ : 0 ≤ θ) (ho : θ*(2*A n-b) ≤ A n-b) :
    let w := (1-θ) • v (n+1) + θ • v n
    (-κ) * ‖w‖^2 ≤ B →
    (∑ i ∈ range (n+1), A i * ⟪v (i+1)-v i,w⟫) + B = ⟪f,w⟫ →
    (∑ i ∈ range (n+1), A i * (‖v (i+1)‖^2-‖v i‖^2)) ≤
      2 * κ * ‖w‖^2 + 2 * ‖w‖ * ‖f‖ := by
  intro w coercive tested
  let d := fun i => ‖v i-w‖^2
  have bound := history_upper d (fun _ => sq_nonneg _) ha hm hb h
  have hlast : d (n+1) = θ^2 * ‖v (n+1)-v n‖^2 := by
    have e : v (n+1)-w = θ • (v (n+1)-v n) := by unfold w; module
    unfold d
    rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hprev : d n = (1-θ)^2 * ‖v (n+1)-v n‖^2 := by
    have e : v n-w = (1-θ) • (v n-v (n+1)) := by unfold w; module
    unfold d
    rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_rev]
  have hneg : (∑ i ∈ range (n+1), A i * (d (i+1)-d i)) ≤ 0 := by
    rw [sum_range_succ]
    refine (add_le_add_left bound _).trans ?_
    rw [hlast, hprev]
    linarith [mul_le_mul_of_nonneg_right (offset_bound hl hb hba hθ ho)
      (sq_nonneg ‖v (n+1)-v n‖)]
  have hid (i : ℕ) : A i * (d (i+1)-d i) =
      A i * (‖v (i+1)‖^2-‖v i‖^2) - 2 * (A i * ⟪v (i+1)-v i,w⟫) := by
    unfold d
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]
    ring
  simp_rw [hid, sum_sub_distrib, ← Finset.mul_sum] at hneg
  linarith [real_inner_le_norm f w]

#print axioms energy

end NonLocalLib.Application.H10Offset
