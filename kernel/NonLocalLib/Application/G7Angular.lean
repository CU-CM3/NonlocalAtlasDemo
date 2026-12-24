module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# G7 · A symmetric continuum moment

Related model for Calder, arXiv:1711.10144v4, Appendix A,
PDF pp. 32–33. This model concerns a linear test increment.
-/

public section
namespace NonLocalLib.Application.G7Angular
open MeasureTheory

-- claim: G7-t8@1
/-- On a reflection-invariant measure, only the odd part of the
density contributes to the linear-test flux with a radial weight.
This model allows any weight profile, without selecting the sign
or kernel normalization of the graph operator or controlling the
nonlinear Taylor remainder. -/
theorem reflected_moment {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [MeasurableNeg X] (μ : Measure X) [μ.IsNegInvariant]
    (q : X →+ ℝ) (w : ℝ → ℝ) (f : X → ℝ) (p : ℝ) :
    let A := fun x => w ‖x‖ * |q x|^(p-2) * q x
    Integrable (fun x => A x * f x) μ →
    Integrable (fun x => A x * f (-x)) μ →
    (∫ x, A x * f x ∂μ) = (∫ x, A x * (f x - f (-x)) ∂μ)/2 := by
  intro A hf hg
  have ha (x : X) : A (-x) = -A x := by
    unfold A
    rw [map_neg, abs_neg, norm_neg]
    ring
  have h := integral_neg_eq_self (fun x => A x * f x) μ
  simp only [ha, neg_mul, integral_neg] at h
  simp_rw [mul_sub]
  rw [integral_sub hf hg]
  linarith

#print axioms reflected_moment

end NonLocalLib.Application.G7Angular
