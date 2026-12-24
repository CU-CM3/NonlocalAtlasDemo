module

public import NonLocalLib.Kernel.Lifting
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# C7 · Kassmann, Mengesha and Scott, arXiv:1805.08817v1

The result-level sources use the 2018 preprint. The ambient data space,
zero-exterior variations and projected bond differences are separate types.
-/

public section

namespace NonLocalLib.Application.C7

open NonLocalLib.Kernel.Lifting NonLocalLib.Kernel.Variational Filter Topology MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]

-- claim: C7-result-2@2
/-- Theorem 2.5, pp. 7–9. For the truncated antisymmetric quadratic
densities q, prove nonnegativity of their limiting integral by controlling
the negative parts. Then use Poincaré–Korn and Lax–Milgram. The common
integrable majorant on negative parts is an additional hypothesis. The
projected kernel identities and the limit representation remain inputs. -/
theorem zeroExterior {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (B : E →L[ℝ] E →L[ℝ] ℝ) (p d : E → ℝ) {P : ℝ} (hP : 0 ≤ P)
    (norm : ∀ v, ‖v‖ ^ 2 ≤ p v + d v) (pk : ∀ v, p v ≤ P * d v)
    (q : E → ℕ → X → ℝ) (row : ∀ v n, Integrable (q v n) μ)
    (majorant : ∀ v, ∃ g : X → ℝ, Integrable g μ ∧
      ∀ n, ∀ᵐ x ∂μ, max (-q v n x) 0 ≤ g x)
    (cancellation : ∀ v, ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε < q v n x)
    (representation : ∀ v, Tendsto (fun n => ∫ x, q v n x ∂μ) atTop (𝓝 (B v v - d v / 2)))
    (f : StrongDual ℝ E) : ∃! u, ∀ v, B u v = f v := by
  have cancel (v : E) : d v / 2 ≤ B v v := by
    obtain ⟨g, hg, maj⟩ := majorant v
    have small : Tendsto (fun n => ∫ x, max (-q v n x) 0 ∂μ) atTop (𝓝 0) := by
      have point : ∀ᵐ x ∂μ, Tendsto (fun n => max (-q v n x) 0) atTop (𝓝 0) := by
        filter_upwards [cancellation v] with x hx
        refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n =>
          hε.trans_le (le_max_right _ _), ?_⟩
        intro ε hε
        filter_upwards [hx ε hε] with n hn
        exact max_lt (by linarith) hε
      have dom (n : ℕ) : ∀ᵐ x ∂μ, ‖max (-q v n x) 0‖ ≤ g x := by
        filter_upwards [maj n] with x hx
        rwa [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      simpa only [integral_zero] using
        (tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) g
          (fun n => (row v n).neg_part.aestronglyMeasurable) hg dom point)
    have le (n : ℕ) : -(∫ x, q v n x ∂μ) ≤ ∫ x, max (-q v n x) 0 ∂μ := by
      rw [← integral_neg]
      exact integral_mono (row v n).neg (row v n).neg_part (fun _ => le_max_left _ _)
    have h := le_of_tendsto_of_tendsto (representation v).neg small (Eventually.of_forall le)
    exact sub_nonneg.mp (neg_nonpos.mp h)
  have hc : 0 < 1 / (2 * (P + 1)) := one_div_pos.mpr (by linarith)
  have hB : IsCoercive B := by
    refine ⟨_, hc, fun v => ?_⟩
    rw [mul_assoc, ← sq]
    exact coercive_of_cancellation B p d hP norm pk cancel v
  exact NonLocalLib.Kernel.Variational.existsUnique B hB f

#print axioms zeroExterior

-- claim: C7-result-4@1
/-- Proposition 2.10, p. 15. Complete the square in a mixed estimate for
the antisymmetric part. The explicit threshold A² + 1/4 then restores
coercivity and unique solvability. Deriving the mixed estimate from the
kernel comparison conditions and identifying the mass form are inputs. -/
theorem shiftedProblem (B M : E →L[ℝ] E →L[ℝ] ℝ) (p d : E → ℝ)
    (A : ℝ) (mass : ∀ v, M v v = p v ^ 2)
    (norm : ∀ v, ‖v‖ ^ 2 ≤ p v ^ 2 + d v ^ 2)
    (lower : ∀ v, d v ^ 2 / 2 - A * d v * p v ≤ B v v)
    (β : ℝ) (threshold : A ^ 2 + 1 / 4 ≤ β) (f : StrongDual ℝ E) :
    ∃! u, ∀ v, B u v + β * M u v = f v := by
  have nonneg (v : E) : 0 ≤ M v v := (sq_nonneg (p v)).trans_eq (mass v).symm
  have h := coercive_shift B M (show (0 : ℝ) < 1 / 4 by norm_num)
    threshold nonneg (garding B M p d A mass norm lower)
  exact NonLocalLib.Kernel.Variational.existsUnique _ h f

#print axioms shiftedProblem

-- claim: C7-result-5@2
/-- Theorem 2.11, (2.19), p. 16. Use a whole-space lifting and the
homogeneous projected bond estimates to obtain existence, uniqueness and
a squared bound for nonzero exterior data. An admissible extension, the
cancellation estimate and the concrete kernel bounds still have to be supplied. -/
theorem projectedLifting {Y F : Type*} [AddCommGroup Y] [NormedAddCommGroup F]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (J : E →+ Y) (T : Y →+ StrongDual ℝ E) (D : Y →+ F)
    (restrict : ∀ v, T (J v) = B v)
    (p : E → ℝ) {P A : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A)
    (norm : ∀ v, ‖v‖ ^ 2 = p v ^ 2 + ‖D (J v)‖ ^ 2)
    (pk : ∀ v, p v ^ 2 ≤ P * ‖D (J v)‖ ^ 2)
    (cancel : ∀ v, ‖D (J v)‖ ^ 2 / 2 ≤ B v v)
    (f : StrongDual ℝ E) (g : Y)
    (extension : ∀ v, |T g v| ≤ ‖D g‖ * ‖D (J v)‖ + A * ‖D g‖ * p v) :
    (∃! u, u - g ∈ Set.range J ∧ T u = f) ∧
    let c := 1 / (2 * (P + 1))
    ∀ u, u - g ∈ Set.range J → T u = f →
      ‖D u‖ ^ 2 ≤ ((1 / c) ^ 2 + ((1 + A) / c + 1) ^ 2) * (‖f‖ ^ 2 + ‖D g‖ ^ 2) := by
  have control (v : E) : ‖D (J v)‖ ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm v]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hp (v : E) : p v ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm v]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hc : 0 < 1 / (2 * (P + 1)) := one_div_pos.mpr (by linarith)
  have lower := coercive_of_cancellation B (fun v => p v ^ 2) (fun v => ‖D (J v)‖ ^ 2)
    hP (fun v => (norm v).le) pk cancel
  have hB : IsCoercive B := by
    refine ⟨_, hc, fun v => ?_⟩
    rw [mul_assoc, ← sq]
    exact lower v
  have ext : ‖T g‖ ≤ (1 + A) * ‖D g‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (add_nonneg zero_le_one hA) (norm_nonneg _))
    intro v
    rw [Real.norm_eq_abs]
    apply (extension v).trans
    have i₁ := mul_le_mul_of_nonneg_left (control v) (norm_nonneg (D g))
    have i₂ := mul_le_mul_of_nonneg_left (hp v) (mul_nonneg hA (norm_nonneg (D g)))
    exact (add_le_add i₁ i₂).trans_eq (by ring)
  exact ⟨exterior_unique B J T (bijective B hB) restrict f g,
    fun u => exterior_bound B J T restrict D control hc lower f g u ext⟩

#print axioms projectedLifting

end NonLocalLib.Application.C7
