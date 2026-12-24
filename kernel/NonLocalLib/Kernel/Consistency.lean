module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import NonLocalLib.Kernel.Quadrature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Moment bounds for continuum and discrete kernels

Weights may be absorbed into the integrand or the measure. No division
by the weight at a point is used. In particular, only the weighted second
moment, rather than the total mass, must be integrable.
-/

public section
namespace NonLocalLib.Kernel.Consistency
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The normalized second moment absorbs a quadratic spatial increment. -/
theorem integral_bound {w r f : X → ℝ} {M B : ℝ} (hB : 0 ≤ B)
    (hi : Integrable (fun x => w x * r x ^ 2) μ)
    (hm : (∫ x, w x * r x ^ 2 ∂μ) ≤ M)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ B * (w x * r x ^ 2)) :
    |∫ x, f x ∂μ| ≤ B * M := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul B) (by
    simpa only [Real.norm_eq_abs] using hb)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hm hB

/-- Integrability is part of the conclusion once the increment is measurable.
The kernel may have a nonintegrable singularity in the absence of the increment. -/
theorem projected {w r a d : X → ℝ} {M B : ℝ} (hB : 0 ≤ B)
    (hi : Integrable (fun x => w x * r x ^ 2) μ)
    (hm : (∫ x, w x * r x ^ 2 ∂μ) ≤ M)
    (hf : AEStronglyMeasurable (fun x => w x * a x * d x) μ)
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x) (ha : ∀ᵐ x ∂μ, |a x| ≤ 1)
    (hd : ∀ᵐ x ∂μ, |d x| ≤ B * r x ^ 2) :
    Integrable (fun x => w x * a x * d x) μ ∧
    |∫ x, w x * a x * d x ∂μ| ≤ B * M := by
  have h : ∀ᵐ x ∂μ, |w x * a x * d x| ≤ B * (w x * r x ^ 2) := by
    filter_upwards [hw, ha, hd] with x hx hx' hd'
    rw [abs_mul, abs_mul, abs_of_nonneg hx]
    exact (mul_le_mul (mul_le_of_le_one_right hx hx') hd' (abs_nonneg _) hx).trans_eq (by ring)
  exact ⟨(hi.const_mul B).mono' hf (by simpa only [Real.norm_eq_abs] using h),
    integral_bound hB hi hm h⟩

/-- A continuum and a finite rule that agree on the comparison function
differ by at most the two second moments times the normalized remainder. -/
theorem compare {ι : Type*} (s : Finset ι) (ω : ι → ℝ) (z : ι → X)
    {w r f p : X → ℝ} {M Q B : ℝ} (hB : 0 ≤ B)
    (hi : Integrable (fun x => w x * r x ^ 2) μ)
    (hf : Integrable (fun x => w x * f x) μ)
    (hp : Integrable (fun x => w x * p x) μ)
    (hm : (∫ x, w x * r x ^ 2 ∂μ) ≤ M)
    (hq : (∑ i ∈ s, |ω i| * r (z i) ^ 2) ≤ Q)
    (reproduce : (∑ i ∈ s, ω i * p (z i)) = ∫ x, w x * p x ∂μ)
    (cont : ∀ᵐ x ∂μ, |w x * (f x - p x)| ≤ B * (w x * r x ^ 2))
    (disc : ∀ i ∈ s, |f (z i) - p (z i)| ≤ B * r (z i) ^ 2) :
    |(∑ i ∈ s, ω i * f (z i)) - ∫ x, w x * f x ∂μ| ≤ B * (M + Q) := by
  have hc : |(∫ x, w x * f x ∂μ) - ∫ x, w x * p x ∂μ| ≤ B * M := by
    rw [← integral_sub hf hp]
    apply integral_bound hB hi hm
    simpa only [mul_sub] using cont
  have hd : |(∑ i ∈ s, ω i * f (z i)) - ∑ i ∈ s, ω i * p (z i)| ≤ B * Q := by
    change |Quadrature.eval s ω (f ∘ z) - Quadrature.eval s ω (p ∘ z)| ≤ _
    rw [Quadrature.eval_sub]
    refine (Quadrature.abs_eval_le s ω _ (fun i => B * r (z i) ^ 2) disc).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq hB)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => le_of_eq (by ring)
  rw [reproduce] at hd
  refine (abs_sub_le _ (∫ x, w x * p x ∂μ) _).trans ?_
  rw [abs_sub_comm (∫ x, w x * p x ∂μ)]
  exact (add_le_add hd hc).trans_eq (by ring)

end NonLocalLib.Kernel.Consistency
