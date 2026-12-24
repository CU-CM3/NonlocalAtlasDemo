module

public import NonLocalLib.Kernel.Lifting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# B7 · Felsinger, Kassmann and Voigt, arXiv:1309.5028v2

J embeds zero-exterior variations in the space Y of admissible data.
D measures the weighted scalar differences. T evaluates the weak form on
the test space E, and g is given on the whole ambient space.
-/

public section

namespace NonLocalLib.Application.B7

open NonLocalLib.Kernel.Lifting

variable {E Y F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [AddCommGroup Y] [NormedAddCommGroup F]

-- claim: B7-t3-5@2
/-- Theorem 3.5, pp. 13–15. Deduce coercivity from a Poincaré bound and
nonnegative cancellation, lift the exterior data and prove a squared energy
estimate. The concrete kernel estimates on the symmetric and antisymmetric
parts, completeness and the representation by J, T and D remain inputs. -/
theorem exteriorData (B : E →L[ℝ] E →L[ℝ] ℝ)
    (J : E →+ Y) (T : Y →+ StrongDual ℝ E) (D : Y →+ F)
    (restrict : ∀ v, T (J v) = B v) (control : ∀ v, ‖D (J v)‖ ≤ ‖v‖)
    (p d : E → ℝ) {P A : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A)
    (norm : ∀ v, ‖v‖ ^ 2 ≤ p v + d v) (poincare : ∀ v, p v ≤ P * d v)
    (cancel : ∀ v, d v / 2 ≤ B v v) (f : StrongDual ℝ E) (g : Y)
    (extension : ∀ v, |T g v| ≤ ‖D g‖ * ‖v‖ + A * ‖D g‖ * ‖v‖) :
    (∃! u, u - g ∈ Set.range J ∧ T u = f) ∧
    let c := 1 / (2 * (P + 1))
    ∀ u, u - g ∈ Set.range J → T u = f →
      ‖D u‖ ^ 2 ≤ ((1 / c) ^ 2 + ((1 + A) / c + 1) ^ 2) * (‖f‖ ^ 2 + ‖D g‖ ^ 2) := by
  have hc : 0 < 1 / (2 * (P + 1)) := one_div_pos.mpr (by linarith)
  have lower := coercive_of_cancellation B p d hP norm poincare cancel
  have hB : IsCoercive B := by
    refine ⟨_, hc, fun v => ?_⟩
    rw [mul_assoc, ← sq]
    exact lower v
  have ext : ‖T g‖ ≤ (1 + A) * ‖D g‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (add_nonneg zero_le_one hA) (norm_nonneg _))
    intro v
    rw [Real.norm_eq_abs]
    exact (extension v).trans_eq (by ring)
  exact ⟨exterior_unique B J T (bijective B hB) restrict f g,
    fun u => exterior_bound B J T restrict D control hc lower f g u ext⟩

#print axioms exteriorData

-- claim: B7-t4-4@1
/-- Theorem 4.4, pp. 20–21. Apply the compact Fredholm alternative after
a coercive shift and recover an estimate retaining the solution's own mass
term. P measures the L² norm, D the energy and R the combined norm.
Compactness of the shift, homogeneous uniqueness by the weak maximum
principle and the kernel estimates are still required. -/
theorem fractionalControl {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
    (B M : E →L[ℝ] E →L[ℝ] ℝ) (J : E →+ Y) (T L : Y →+ StrongDual ℝ E)
    (D : Y →+ F) (P : Y →+ G) (R : Y →+ H)
    (split : ∀ u, ‖R u‖ ^ 2 = ‖P u‖ ^ 2 + ‖D u‖ ^ 2)
    (control : ∀ v, ‖R (J v)‖ ≤ ‖v‖)
    (restrict : ∀ v, T (J v) = B v) (shift : ∀ v, L (J v) = M v)
    (compact : IsCompactOperator M) (homogeneous : ∀ v, B v = 0 → v = 0)
    {c A K : ℝ} (hc : 0 < c) (lower : ∀ v, c * ‖v‖ ^ 2 ≤ (B + M) v v)
    (mass : ∀ u, ‖L u‖ ≤ K * ‖P u‖) (f : StrongDual ℝ E) (g : Y)
    (extension : ‖T g + L g‖ ≤ A * ‖R g‖) :
    (∃! u, u - g ∈ Set.range J ∧ T u = f) ∧
    ∀ u, u - g ∈ Set.range J → T u = f →
      ‖D u‖ ^ 2 ≤ ((1 / c) ^ 2 + (A / c + 1) ^ 2) *
        (2 * ‖f‖ ^ 2 + 2 * K ^ 2 * ‖P u‖ ^ 2 + (‖P g‖ ^ 2 + ‖D g‖ ^ 2)) := by
  have hshift : IsCoercive (B + M) := by
    refine ⟨c, hc, fun v => ?_⟩
    rw [mul_assoc, ← sq]
    exact lower v
  have bij := bijective_of_compact_shift B M hshift compact homogeneous
  refine ⟨exterior_unique B J T bij restrict f g, ?_⟩
  intro u hu test
  have agree (v : E) : (T + L) (J v) = (B + M) v := by
    change T (J v) + L (J v) = B v + M v
    rw [restrict, shift]
  have bound := exterior_bound (B + M) J (T + L) agree R control hc lower
    (f + L u) g u (M := A) extension hu (by change T u + L u = _; rw [test])
  have load : ‖f + L u‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 + 2 * K ^ 2 * ‖P u‖ ^ 2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le f (L u)).trans (add_le_add_right (mass u) _)) 2).trans
    linarith only [sq_nonneg (‖f‖ - K * ‖P u‖)]
  rw [split g] at bound
  have energy : ‖D u‖ ^ 2 ≤ ‖R u‖ ^ 2 := by
    rw [split]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (energy.trans bound).trans (mul_le_mul_of_nonneg_left (add_le_add_left load _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))

#print axioms fractionalControl

end NonLocalLib.Application.B7
