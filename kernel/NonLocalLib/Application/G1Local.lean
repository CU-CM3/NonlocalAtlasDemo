module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# G1 · Directional first variation and neighbourhood moments

Buades, Coll and Morel, PDF pp. 9 and 12–14. Work with positive
bandwidth, normalizing the interval or disk measure to mass one.
-/

public section
namespace NonLocalLib.Application.G1Local
open MeasureTheory

-- claim: G1-t2-5@2
/-- First variation along a smooth direction. The TV derivative at
the minimizer is minus the curvature pairing K. The derivative of
the fidelity quadratic gives the sign and factor of the pairing
with the removed image. This does not identify a curvature on flat
facets or turn a weak equation into a pointwise one. -/
theorem variation {V : ℝ → ℝ} {K L a A B : ℝ} (hL : 0 < L)
    (h : HasDerivAt V (-K) 0)
    (minim : IsLocalMin (fun t : ℝ => V t + L * (A - 2*t*a + t^2*B)) 0) :
    a = -K / (2*L) := by
  have d : HasDerivAt (fun t : ℝ => A - 2*t*a + t^2*B) (-2*a) 0 := by
    convert ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const a).const_sub A).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const B) using 1
    norm_num
  have hz := minim.hasDerivAt_eq_zero (h.add (d.const_mul L))
  rw [eq_div_iff (by positivity : (2:ℝ)*L ≠ 0)]
  linarith

#print axioms variation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

-- claim: G1-t2-8@1
/-- Integrate the even Taylor terms against a normalized interval
measure with second moment 1/3 and fourth moment 1/5. The ratio gives
the coefficient in Theorem 2.8 with a positive denominator in the
small-ratio window. The exponential Taylor error is not estimated. -/
theorem interval_coefficient {X₂ X₄ : X → ℝ} (t a r : ℝ) (ht : t^2 ≤ 1)
    (i₂ : Integrable X₂ μ) (i₄ : Integrable X₄ μ)
    (h₂ : (∫ x, X₂ x ∂μ) = 1/3) (h₄ : (∫ x, X₄ x ∂μ) = 1/5) :
    0 < (∫ x, (1 - t^2*X₂ x) ∂μ) ∧
    (-r^2/2) * (∫ x, a * (X₂ x - (3*t^2)*X₄ x) ∂μ) /
      (∫ x, (1 - t^2*X₂ x) ∂μ) =
      (-r^2/2) * ((1/3-3*t^2/5)/(1-t^2/3)) * a := by
  rw [integral_sub (integrable_const _) (i₂.const_mul _), integral_const, integral_const_mul,
    h₂, integral_const_mul, integral_sub i₂ (i₄.const_mul _), integral_const_mul, h₂, h₄]
  simp only [probReal_univ, one_smul]
  exact ⟨by linarith, by ring_nf⟩

#print axioms interval_coefficient

-- claim: G1-t2-9@1
/-- Normal and tangential quadratic terms on a disk. The normalized
second moments are both 1/4. The pure and mixed fourth moments 1/8
and 1/24 give different coefficients. Assume the moment identities
and cancellation of the odd and mixed Hessian terms. This computes
the truncated expression, without asserting bounds for the remainder. -/
theorem disk_coefficients {X₂ Y₂ X₄ XY : X → ℝ} (t a b r : ℝ) (ht : t^2 ≤ 1)
    (ix : Integrable X₂ μ) (iy : Integrable Y₂ μ)
    (ip : Integrable X₄ μ) (im : Integrable XY μ)
    (hx : (∫ x, X₂ x ∂μ) = 1/4) (hy : (∫ x, Y₂ x ∂μ) = 1/4)
    (hp : (∫ x, X₄ x ∂μ) = 1/8) (hm : (∫ x, XY x ∂μ) = 1/24) :
    0 < (∫ x, (1 - t^2*X₂ x) ∂μ) ∧
    (-r^2/2) * (∫ x, (a * X₂ x + b * Y₂ x) - (3*t^2) * (a * X₄ x + b * XY x) ∂μ) /
      (∫ x, (1 - t^2*X₂ x) ∂μ) =
      (-r^2/8) * (((1 - 3*t^2/2)/(1-t^2/4))*a + ((1-t^2/2)/(1-t^2/4))*b) := by
  have h₂ : Integrable (fun x => a*X₂ x + b*Y₂ x) μ := (ix.const_mul _).add (iy.const_mul _)
  have h₄ : Integrable (fun x => a*X₄ x + b*XY x) μ := (ip.const_mul _).add (im.const_mul _)
  rw [integral_sub (integrable_const _) (ix.const_mul _), integral_const, integral_const_mul,
    hx, integral_sub h₂ (h₄.const_mul _), integral_const_mul,
    integral_add (ix.const_mul _) (iy.const_mul _), integral_add (ip.const_mul _) (im.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hx, hy, hp, hm]
  simp only [probReal_univ, one_smul]
  exact ⟨by linarith, by ring_nf⟩

#print axioms disk_coefficients

end NonLocalLib.Application.G1Local
