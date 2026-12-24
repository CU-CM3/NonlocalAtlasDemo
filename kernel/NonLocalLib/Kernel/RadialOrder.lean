module

public import NonLocalLib.Kernel.RadialDerivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fractional-order growth of the angular derivative symbol -/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.RadialDerivative

variable {s : ℝ}

theorem sin_order (hs : 0 ≤ s) (hs' : s ≤ 1) (x : ℝ) : |sin x| ≤ |x| ^ s := by
  rcases le_total |x| 1 with hx | hx
  · refine (abs_sin_le_abs (x := x)).trans ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg x) hx hs hs'
  · exact (abs_sin_le_one x).trans (Real.one_le_rpow hx hs)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} {k : ℝ → ℝ}

def moment (k : ℝ → ℝ) (s : ℝ) (z : E) := k ‖z‖ * ‖z‖ ^ ((1 : ℝ) + s)

theorem order_bound (hk : ∀ r, 0 ≤ r → 0 ≤ k r) (he : ‖e‖ = 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hm : Integrable (moment (E := E) k s)) (ξ : E) :
    |amplitude k e ξ| ≤ (∫ z : E, moment k s z) * ‖ξ‖ ^ s := by
  rw [amplitude, ← Real.norm_eq_abs, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hm.mul_const _)
  filter_upwards with z
  have hz := hk _ (norm_nonneg z)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hz, abs_mul]
  have hsin := (sin_order hs hs' ⟪ξ, z⟫).trans
    (Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm ξ z) hs)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (abs_real_inner_le_norm e z) hsin (abs_nonneg _) (by positivity)) hz).trans_eq ?_
  rw [he, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), moment,
    Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_one hs, Real.rpow_one]
  ring

end NonLocalLib.Kernel.RadialDerivative
