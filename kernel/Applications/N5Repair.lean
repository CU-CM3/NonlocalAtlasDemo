module

public import Applications.N5MinimumNorm
public import NonlocalKernel.SingularQuadrature
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring

/-!
# N5 · A sufficient quantitative condition for a signed rule

This is a separate sufficient-condition result inspired by the estimate
at CMAME 343 (2019), pp. 155–156, Theorem 2.1. No new evidence is attached
to the original assertion. The weighted polynomial must lie in the test
span. We assume an absolute envelope on the kernel, a Taylor bound, and
a scaled lower bound on the row map relative to the size of the moments.
We retain the unit ball measure in the constant.
-/

@[expose] public section
noncomputable section
namespace Applications.N5Repair
open MeasureTheory Metric Matrix NonlocalKernel NonlocalKernel.Quadrature
  NonlocalKernel.MinimumNorm NonlocalKernel.SingularQuadrature Applications.N5MinimumNorm

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Fintype ι] [Fintype κ]
  {μ : Measure E} [μ.IsAddHaarMeasure] {x : E} {δ α A L W : ℝ}
  {n : ℕ} {K u : E → ℝ} {z : κ → E} {w : κ → ℝ}

/-- The test family can include repeated or rescaled moments.
Only the weighted local approximant has to belong to its span. -/
structure Fit (ι : Type*) [Fintype ι] (μ : Measure E) (x : E) (δ α A L : ℝ)
    (n : ℕ) (K u : E → ℝ) (z : κ → E) (w : κ → ℝ) where
  tests : ι → E → ℝ
  polynomial : E → ℝ
  coefficients : ι → ℝ
  nodes : ∀ j, z j ∈ ball x δ
  momentsExist : ∀ i, IntegrableOn (tests i) (ball x δ) μ
  target : AEStronglyMeasurable (fun y => K y * u y) (μ.restrict (ball x δ))
  span : ∀ y ∈ ball x δ, K y * polynomial y = ∑ i, coefficients i * tests i y
  minimizer : IsMinimum (samples tests z) (moments tests (μ.restrict (ball x δ))) w
  remainder : Remainder x δ α (n+1) A L K u polynomial

variable (R : Fit ι μ x δ α A L n K u z w)

/-- A sufficient condition expressed entirely in the test matrix and
its moment data. The lower bound σ may vary with the rule. -/
def Fit.Stable (W : ℝ) : Prop :=
  0 ≤ W ∧ ∃ σ : ℝ, 0 < σ ∧
    (∀ y, σ * cost y ≤ cost ((samples R.tests z)ᵀ *ᵥ y)) ∧
    Fintype.card κ * cost (moments R.tests (μ.restrict (ball x δ))) ≤
      σ * (W * δ ^ (Module.finrank ℝ E : ℝ)) ^ 2

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Fit.reproduced :
    IntegrableOn (fun y => K y * R.polynomial y) (ball x δ) μ ∧
    eval Finset.univ w (fun j => K (z j) * R.polynomial (z j)) =
      ∫ y in ball x δ, K y * R.polynomial y ∂μ := by
  let F := fun y => ∑ i, R.coefficients i * R.tests i y
  have hi : IntegrableOn F (ball x δ) μ :=
    integrable_finsetSum _ fun i _ => (R.momentsExist i).const_mul _
  have he : Set.EqOn (fun y => K y * R.polynomial y) F (ball x δ) :=
    fun y hy => R.span y hy
  refine ⟨hi.congr_fun he.symm measurableSet_ball, ?_⟩
  rw [show (fun j => K (z j) * R.polynomial (z j)) = (fun j => F (z j)) from
      funext (fun j => R.span _ (R.nodes j)),
    setIntegral_congr_fun measurableSet_ball he]
  exact span_exact _ _ _ R.momentsExist R.minimizer.1 R.coefficients

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Fit.variation (h : R.Stable W) :
    Quadrature.variation Finset.univ w ≤ W * δ ^ (Module.finrank ℝ E : ℝ) := by
  obtain ⟨hw, σ, hs, hB, hg⟩ := h
  exact R.minimizer.variation_bound hs hB
    (mul_nonneg hw (Real.rpow_nonneg R.remainder.radius.le _)) hg

theorem ball_mass (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) (hδ : 0 < δ) :
    μ.real (ball x δ) = μ.real (ball 0 1) * δ ^ (Module.finrank ℝ E : ℝ) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hδ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hδ.le _), Real.rpow_natCast, mul_comm]
  rfl

include R in
/-- The error transfer also applies to dependent rows once a bound
on the total variation of the selected rule is available. -/
theorem Fit.of_variation
    (h : Quadrature.variation Finset.univ w ≤ W * δ ^ (Module.finrank ℝ E : ℝ)) :
    |(∫ y in ball x δ, K y * u y ∂μ) - eval Finset.univ w (fun j => K (z j) * u (z j))| ≤
      (μ.real (ball 0 1) + W) * (A * L) * δ ^ ((n:ℝ)+1-α+Module.finrank ℝ E) := by
  obtain ⟨hp, he⟩ := R.reproduced
  exact R.remainder.error measure_ball_lt_top hp R.target
    (ball_mass μ x R.remainder.radius).le Finset.univ w z
    (fun j _ => R.nodes j) he h

/-- Sufficient replacement estimate. No coefficient is assumed positive.
A common W gives a uniform estimate on the chosen family of rules. -/
theorem Fit.repaired (h : R.Stable W) :
    |(∫ y in ball x δ, K y * u y ∂μ) - eval Finset.univ w (fun j => K (z j) * u (z j))| ≤
      (μ.real (ball 0 1) + W) * (A * L) * δ ^ ((n:ℝ)+1-α+Module.finrank ℝ E) :=
  R.of_variation (R.variation h)

/-- Another sufficient condition allows dependent rows. A single
nonnegative feasible comparison rule with the correct mass suffices.
The chosen minimizer itself can have negative entries. -/
theorem Fit.of_comparator (v : κ → ℝ) (hv : ∀ j, 0 ≤ v j)
    (hm : ∑ j, v j = μ.real (ball x δ))
    (hf : samples R.tests z *ᵥ v = moments R.tests (μ.restrict (ball x δ))) :
    |(∫ y in ball x δ, K y * u y ∂μ) - eval Finset.univ w (fun j => K (z j) * u (z j))| ≤
      (μ.real (ball 0 1) + Real.sqrt (Fintype.card κ) * μ.real (ball 0 1)) *
      (A * L) * δ ^ ((n:ℝ)+1-α+Module.finrank ℝ E) := by
  apply R.of_variation
  have hc := variation_le_of_cost Finset.univ w v (R.minimizer.2 _ hf) (fun j _ => hv j)
  rw [Finset.card_univ, hm, ball_mass μ x R.remainder.radius, ← mul_assoc] at hc
  exact hc

/-- With the extra material scaling δ^(-(d+1)), the rate loses d+1
powers. A positive residual exponent requires n > α. -/
theorem Fit.scaled (h : R.Stable W) :
    |δ ^ (-(Module.finrank ℝ E : ℝ)-1) * (∫ y in ball x δ, K y * u y ∂μ) -
      δ ^ (-(Module.finrank ℝ E : ℝ)-1) * eval Finset.univ w (fun j => K (z j) * u (z j))| ≤
      (μ.real (ball 0 1) + W) * (A * L) * δ ^ ((n:ℝ)-α) := by
  rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos R.remainder.radius _)]
  refine (mul_le_mul_of_nonneg_left (R.repaired h)
    (Real.rpow_nonneg R.remainder.radius.le _)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add R.remainder.radius]
  congr 2
  ring

#print axioms Fit.repaired
#print axioms Fit.of_comparator
#print axioms Fit.scaled

end Applications.N5Repair
