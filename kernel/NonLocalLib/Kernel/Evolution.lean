module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evolution estimates for dissipative problems

These statements are independent of the discretization and of the choice
of a nonlocal operator. Time differentiability is required in the interior
only. The error argument never differentiates a norm at a zero.
-/

public section
namespace NonLocalLib.Kernel.Evolution
open Set Real

/-- Quantitative monotonicity of the cubic. Equality is attained when b = −a. -/
theorem cubic_strong (a b : ℝ) :
    (a - b) ^ 4 ≤ 4 * ((a ^ 3 - b ^ 3) * (a - b)) := by
  nlinarith only [sq_nonneg ((a - b) * (a + b))]

theorem cubic (a b : ℝ) : 0 ≤ (a ^ 3 - b ^ 3) * (a - b) := by
  linarith only [cubic_strong a b, show 0 ≤ (a - b) ^ 4 by positivity]

/-- Integrating factor with a time-dependent coefficient, on a closed time interval. -/
theorem integratingFactor {T : ℝ} (hT : 0 ≤ T) (y B : ℝ → ℝ)
    (hy : ContinuousOn y (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (h0 : B 0 = 0)
    (step : ∀ t ∈ Ioo 0 T, ∃ v b : ℝ, HasDerivAt y v t ∧ HasDerivAt B b t ∧ v ≤ b * y t) :
    y T ≤ y 0 * exp (B T) := by
  have hanti : AntitoneOn (fun t => y t * exp (-B t)) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hy.mul (Real.continuous_exp.comp_continuousOn hB.neg))
    · rw [interior_Icc]
      intro t ht
      obtain ⟨v, b, hv, hb, _⟩ := step t ht
      exact (hv.mul hb.neg.exp).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨v, b, hv, hb, h⟩ := step t ht
      refine (hv.mul hb.neg.exp).deriv.trans_le ?_
      simp only [Pi.neg_apply]
      nlinarith only [mul_le_mul_of_nonneg_right h (exp_pos (-B t)).le]
  have h := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simpa only [h0, neg_zero, exp_zero, mul_one, exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (exp_pos (B T))] using h

/-- A logistic energy inequality with finite reference mass V propagates
the invariant region E ≤ V. The input E² ≤ V Q represents spatial duality. -/
theorem logistic {T V : ℝ} (hV : 0 < V) (hT : 0 ≤ T) (E : ℝ → ℝ)
    (hc : ContinuousOn E (Icc 0 T)) (hinit : E 0 ≤ V)
    (energy : ∀ t ∈ Ioo 0 T, ∃ v Q : ℝ, HasDerivAt E v t ∧
      v ≤ 2 * (E t - Q) ∧ E t ^ 2 ≤ V * Q) :
    E T ≤ V := by
  have h := integratingFactor hT (fun t => E t - V) (fun t => -2 * t)
    (hc.sub continuousOn_const) (continuousOn_const.mul continuousOn_id) (mul_zero _) (by
      intro t ht
      obtain ⟨v, Q, hv, hd, hQ⟩ := energy t ht
      refine ⟨v, -2, hv.sub_const _, ?_, ?_⟩
      · simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
      · have aux : 2 * E t - V ≤ Q := by
          apply le_of_mul_le_mul_left _ hV
          nlinarith only [hQ, sq_nonneg (E t - V)]
        linarith)
  exact sub_nonpos.mp (h.trans (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hinit) (exp_pos _).le))

/-- A common initial state and an integrated consistency bound control the
final error. The scale σ may be a power of a mesh, time step or horizon. -/
theorem error {T K M σ : ℝ} (hσ : 0 ≤ σ) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (e A : ℝ → ℝ) (hc : ContinuousOn (fun t => e t ^ 2) (Icc 0 T))
    (ha : ContinuousOn A (Icc 0 T)) (he0 : e 0 = 0) (ha0 : A 0 = 0) (hM : A T ≤ M)
    (energy : ∀ t ∈ Ioo 0 T, ∃ v a : ℝ, HasDerivAt (fun s => e s ^ 2) v t ∧
      HasDerivAt A a t ∧ 0 ≤ a ∧ v ≤ 2 * K * e t ^ 2 + 2 * σ * a * e t) :
    e T ≤ exp ((2 * K * T + M) / 2) * σ := by
  have h := integratingFactor hT (fun t => e t ^ 2 + σ ^ 2) (fun t => 2 * K * t + A t)
    (hc.add continuousOn_const) ((continuousOn_const.mul continuousOn_id).add ha)
    (by simp [ha0]) (by
      intro t ht
      obtain ⟨v, a, hv, hA, hpos, hvb⟩ := energy t ht
      refine ⟨v, 2 * K + a, hv.add_const _, ?_, ?_⟩
      · simpa using ((hasDerivAt_id' t).const_mul (2 * K)).fun_add hA
      · nlinarith only [hvb, mul_nonneg hpos (sq_nonneg (e t - σ)),
          mul_nonneg hK (show 0 ≤ σ ^ 2 by positivity)])
  have hsq : e T ^ 2 ≤ (exp ((2 * K * T + M) / 2) * σ) ^ 2 := by
    calc
      _ ≤ e T ^ 2 + σ ^ 2 := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := h
      _ ≤ σ ^ 2 * exp (2 * K * T + M) := by
        simp only [he0, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
      _ = _ := by rw [mul_pow, sq (exp _), ← exp_add, add_halves, mul_comm]
  nlinarith only [hsq, show 0 ≤ exp ((2 * K * T + M) / 2) * σ by positivity]

end NonLocalLib.Kernel.Evolution
