module

public import NonLocalLib.Kernel.PowerWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N19 · Weighted tensor elements, interior estimates

Nochetto–Otárola–Salgado, §§4.2.2–4.2.3. The normed spaces below
represent the patch and element spaces. Different patch intervals are
allowed for different vertices. The quantitative A₂ estimate is
computed from the power weight, including on the bottom layer.
-/

@[expose] public section
noncomputable section
open NonLocalLib.Kernel.PowerWeight
namespace NonLocalLib.Application.N19Interior

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

-- claim: N19-t4-6@1
/-- Theorem 4.6, p. 24. Starting from local coefficient estimates of
the form (4.26)–(4.27) after cancelling the horizontal scale, assemble
the interpolant, prove (4.23), then subtract a reproduced constant for
(4.24). The coefficient estimates, reproduction and patch Poincaré
inequality require the actual averaged interpolant. -/
theorem stability (R P : E →ₗ[ℝ] F) (basis : ι → F) (nodal : ι → E → ℝ)
    (a b : ι → ℝ) (α C : ℝ) (hl : -1 < α) (hr : α < 1) (hC : 0 ≤ C)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (restrict : ∀ w, ‖R w‖ ≤ ‖w‖)
    (assemble : ∀ w, P w = ∑ i, nodal i w • basis i)
    (hb : ∀ i, ‖basis i‖ ≤ Real.sqrt (mass (a i) (b i) α))
    (hc : ∀ i w, |nodal i w| ≤
      C * ‖w‖ * Real.sqrt (mass (a i) (b i) (-α)) / (b i - a i)) :
    let K := Fintype.card ι * C / Real.sqrt (1 - α ^ 2)
    (∀ w, ‖P w‖ ≤ K * ‖w‖) ∧
    (∀ w q : E, ∀ hx hy X Y : ℝ, R q = P q → ‖w - q‖ ≤ hx * X + hy * Y →
      ‖R w - P w‖ ≤ (1 + K) * (hx * X + hy * Y)) := by
  intro K
  have bound (w : E) : ‖P w‖ ≤ K * ‖w‖ := by
    rw [assemble]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : ι, C * ‖w‖ / Real.sqrt (1 - α ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        have h := geometricMean hl hr (ha i) (hab i).le
        have pos := sub_pos.mpr (hab i)
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul (hc i w) (hb i) (norm_nonneg _) ((abs_nonneg _).trans (hc i w))).trans ?_
        rw [div_mul_eq_mul_div, mul_assoc, mul_comm (Real.sqrt (mass _ _ (-α)))]
        exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h (mul_nonneg hC (norm_nonneg _))) pos.le).trans_eq
          (by rw [← mul_div_assoc, mul_div_right_comm, mul_div_cancel_right₀ _ pos.ne'])
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        unfold K
        ring
  refine ⟨bound, fun w q hx hy X Y rep hp => ?_⟩
  have eq : R w - P w = R (w - q) - P (w - q) := by
    rw [map_sub, map_sub, rep, sub_sub_sub_cancel_right]
  rw [eq]
  calc
    _ ≤ ‖w - q‖ + K * ‖w - q‖ :=
      (norm_sub_le _ _).trans (add_le_add (restrict _) (bound _))
    _ = (1 + K) * ‖w - q‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by unfold K; positivity)

#print axioms stability

-- claim: N19-t4-7@1
/-- Theorem 4.7, equation (4.40) and the estimate below it, p. 28.
The two families are the horizontal derivatives of the lower and upper
layer basis functions, including the respective vertical factors. The
partition of unity on each layer permits independent reference values.
This step reduces the derivative norm to differences of nodal values.
Bounding those differences by Hessian norms is separate. -/
theorem horizontal (lower upper : ι → F) (a b : ι → ℝ)
    (ha : ∑ i, lower i = 0) (hb : ∑ i, upper i = 0) (i₀ : ι) :
    ‖(∑ i, a i • lower i) + ∑ i, b i • upper i‖ ≤
      (∑ i, |a i - a i₀| * ‖lower i‖) + ∑ i, |b i - b i₀| * ‖upper i‖ := by
  have one (d : ι → F) (q : ι → ℝ) (h : ∑ i, d i = 0) :
      ‖∑ i, q i • d i‖ ≤ ∑ i, |q i - q i₀| * ‖d i‖ := by
    have eq : ∑ i, (q i - q i₀) • d i = ∑ i, q i • d i := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, h, smul_zero, sub_zero]
    rw [← eq]
    simpa only [norm_smul, Real.norm_eq_abs] using
      norm_sum_le Finset.univ (fun i => (q i - q i₀) • d i)
  exact (norm_add_le _ _).trans (add_le_add (one lower a ha) (one upper b hb))

#print axioms horizontal

end NonLocalLib.Application.N19Interior
