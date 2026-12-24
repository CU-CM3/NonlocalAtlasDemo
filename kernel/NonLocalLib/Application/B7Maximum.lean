module

public import NonLocalLib.Kernel.LogBarrier
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# B7 · Logarithmic test at a putative positive supremum
-/

public section

open MeasureTheory Set NonLocalLib.Kernel.LogBarrier

namespace NonLocalLib.Application.B7Maximum

-- claim: B7-t4-1@1
/-- Theorem 4.1, pp. 17–19. For the normalized positive part v,
deduce that a finite-measure plateau at one is null. Use the
regularized test inequality (4.4), the bound on the antisymmetric
kernel ratio and a Poincaré estimate. R is kₐ²/kₛ and c may be D⁻².
The passage to the tests, integrability and the uniform product
bound are inputs. The first part of the proof, which forces a
positive supremum to be attained on a set of positive measure,
is still needed for the maximum principle. -/
theorem nullPlateau {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S R : X × X → ℝ} {A : Set X} {v : X → ℝ} {P M c : ℝ}
    (hA : MeasurableSet A) (finite : μ A ≠ ⊤) (flat : ∀ x ∈ A, v x = 1)
    (one : ∀ x, v x ≤ 1) (pos : ∀ q, 0 ≤ S q)
    (anti : ∀ q, R q ≤ c * S q) (hc : c < 1) (hp : 0 ≤ P)
    (tests : ∀ ε : ℝ, 0 < ε → ε < 1 →
      let V := fun x => (1 - ε) * v x
      Integrable (diff S V) (μ.prod μ) ∧ Integrable (rhs R V) (μ.prod μ) ∧
      Integrable (prod R V) (μ.prod μ) ∧ Integrable (logSquare S V) (μ.prod μ) ∧
      Integrable (fun x => Real.log (1 - V x) ^ 2) μ ∧
      (∫ q, prod R V q ∂μ.prod μ) ≤ M ∧
      (∫ q, diff S V q ∂μ.prod μ) ≤ (∫ q, rhs R V q ∂μ.prod μ) ∧
      (∫ x, Real.log (1 - V x) ^ 2 ∂μ) ≤
        P * (∫ q, logSquare S V q ∂μ.prod μ)) :
    μ A = 0 := by
  let B := P * (16 * M / (1 - c))
  have upper (t : ℝ) (ht : 0 < t) : μ.real A * t ^ 2 ≤ B := by
    let ε := Real.exp (-t)
    let V := fun x => (1 - ε) * v x
    have hε : 0 < ε := Real.exp_pos _
    have small : ε < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
    have vc (x : X) : V x < 1 := by
      have h := mul_le_mul_of_nonneg_left (one x) (sub_nonneg.mpr small.le)
      unfold V
      linarith only [h, hε]
    obtain ⟨fi, fr, fp, fl, fs, bound, test, poincare⟩ := tests ε hε small
    have full := poincare.trans (mul_le_mul_of_nonneg_left
      (absorb vc pos anti hc fi fr fp fl bound test) hp)
    refine le_trans ?_ full
    have lhs : (∫ x, A.indicator (fun _ => t ^ 2) x ∂μ) = μ.real A * t ^ 2 := by
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul]
    rw [← lhs]
    apply integral_mono ((integrableOn_const finite).integrable_indicator hA) fs
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      dsimp only
      rw [flat x hx, mul_one, sub_sub_cancel, show ε = Real.exp (-t) from rfl,
        Real.log_exp, neg_sq]
    · rw [indicator_of_notMem hx]
      exact sq_nonneg _
  by_contra ne
  have mass : 0 < μ.real A := ENNReal.toReal_pos ne finite
  let t := max 1 (B / μ.real A + 1)
  have large : 1 ≤ t := le_max_left _ _
  have gt : B / μ.real A + 1 ≤ t := le_max_right _ _
  have lt : B < t ^ 2 * μ.real A :=
    (div_lt_iff₀ mass).mp (by nlinarith only [gt, large])
  exact lt.not_ge (by rw [mul_comm]; exact upper t (zero_lt_one.trans_le large))

#print axioms nullPlateau

end NonLocalLib.Application.B7Maximum
