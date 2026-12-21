import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Du–Yang (2016), §3. Scalar energy arguments, after taking the Galerkin inner product.
这里不假设误差范数在零点可微。只对误差平方求导。
-/
namespace Nonlocal.S02
open Set Real

/-- The cubic reaction dissipates differences pointwise. -/
theorem cubic (a b : ℝ) : 0 ≤ (a ^ 3 - b ^ 3) * (a - b) := by
  have h : 0 ≤ a ^ 2 + a*b + b ^ 2 := by nlinarith [sq_nonneg (a + b)]
  convert mul_nonneg (sq_nonneg (a - b)) h using 1
  ring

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

-- claim: S02-theorem-4@1
/-- First estimate only. E = ‖u‖₂², Q = ∫u⁴. The last input is spatial Cauchy–Schwarz.
    仅证明第一项。尚需从谱系统得到能量不等式和初值界。 -/
theorem massBound {T : ℝ} (hT : 0 ≤ T) (E : ℝ → ℝ)
    (hc : ContinuousOn E (Icc 0 T)) (hinit : E 0 ≤ 2 * π)
    (energy : ∀ t ∈ Ioo 0 T, ∃ v Q : ℝ, HasDerivAt E v t ∧
      v ≤ 2 * (E t - Q) ∧ E t ^ 2 ≤ (2 * π) * Q) :
    E T ≤ 2 * π := by
  have h := integratingFactor hT (fun t => E t - 2 * π) (fun t => -2 * t)
    (hc.sub continuousOn_const) (continuousOn_const.mul continuousOn_id) (mul_zero _) (by
      intro t ht
      obtain ⟨v, Q, hv, hd, hQ⟩ := energy t ht
      refine ⟨v, -2, hv.sub_const _, ?_, ?_⟩
      · simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
      · have aux : 2 * E t - 2 * π ≤ Q := by
          apply le_of_mul_le_mul_left _ (show 0 < 2 * π by positivity)
          nlinarith only [hQ, sq_nonneg (E t - 2 * π)]
        linarith)
  exact sub_nonpos.mp (h.trans (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hinit) (exp_pos _).le))
#print axioms massBound

-- claim: S02-theorem-5@1
/-- E = e², e = ‖uδ - u₀‖₂. A accumulates the nonnegative consistency coefficient.
    A(T) ≤ M is an L¹-in-time input, uniform in N. No uniform pointwise bound is needed.
    共同初值和累积残差界推出二阶误差。K、M 的一致性仍须由原问题证明。 -/
theorem secondOrder {T K M δ : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (e A : ℝ → ℝ) (hc : ContinuousOn (fun t => e t ^ 2) (Icc 0 T))
    (ha : ContinuousOn A (Icc 0 T)) (he0 : e 0 = 0) (ha0 : A 0 = 0) (hM : A T ≤ M)
    (energy : ∀ t ∈ Ioo 0 T, ∃ v a : ℝ, HasDerivAt (fun s => e s ^ 2) v t ∧
      HasDerivAt A a t ∧ 0 ≤ a ∧ v ≤ 2 * K * e t ^ 2 + 2 * δ ^ 2 * a * e t) :
    e T ≤ exp ((2 * K * T + M) / 2) * δ ^ 2 := by
  have h := integratingFactor hT (fun t => e t ^ 2 + δ ^ 4) (fun t => 2 * K * t + A t)
    (hc.add continuousOn_const) ((continuousOn_const.mul continuousOn_id).add ha)
    (by simp [ha0]) (by
      intro t ht
      obtain ⟨v, a, hv, hA, hpos, hvb⟩ := energy t ht
      refine ⟨v, 2 * K + a, hv.add_const _, ?_, ?_⟩
      · simpa using ((hasDerivAt_id' t).const_mul (2 * K)).add hA
      · nlinarith only [hvb, mul_nonneg hpos (sq_nonneg (e t - δ ^ 2)),
          mul_nonneg hK (show 0 ≤ δ ^ 4 by positivity)])
  have hsq : e T ^ 2 ≤ (exp ((2 * K * T + M) / 2) * δ ^ 2) ^ 2 := by
    calc
      _ ≤ e T ^ 2 + δ ^ 4 := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := h
      _ ≤ δ ^ 4 * exp (2 * K * T + M) := by
        simp only [he0, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
      _ = _ := by rw [mul_pow, sq (exp _), ← exp_add, add_halves]; ring
  nlinarith only [hsq, show 0 ≤ exp ((2 * K * T + M) / 2) * δ ^ 2 by positivity]
#print axioms secondOrder

end Nonlocal.S02
