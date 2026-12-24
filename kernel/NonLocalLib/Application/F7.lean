module

public import NonLocalLib.Kernel.FractionalPV
public import NonLocalLib.Kernel.AngularTransform

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology NonLocalLib.Kernel.Fractional

namespace NonLocalLib.Application.F7

/-- Absolute integrability and the uniform bound from the centered formula imply L². -/
theorem squareIntegrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) (e : E) (f : SchwartzMap E ℂ) :
    MemLp (laplace s e f) 2 := by
  have hi := laplace_integrable e (schwartz_integrable hs hs' f)
  obtain ⟨b, hb, hbound⟩ := centered_dominated hs hs' f
  let C := ‖(2 * (symbol s e : ℂ))⁻¹‖ * ∫ z, b z
  have hc (x : E) : ‖laplace s e f x‖ ≤ C := by
    rw [laplace, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hb (ae_of_all _ (hbound x)))
      (norm_nonneg _)
  rw [memLp_two_iff_integrable_sq_norm hi.1]
  have hm := laplace_continuous hs hs' e f
  apply (hi.norm.const_mul C).mono' (hm.norm.pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)

-- claim: F7-result-2@1
/-- Proposition 3.3, equation (3.8), for complex Schwartz functions in a nontrivial
finite-dimensional real inner product space. The excluded-ball integrals of (3.1)
converge pointwise to the centered operator. The output belongs to L². Its transform has
multiplier ‖ξ‖^(2s) and the inverse transform reconstructs it at every point.
The normalization (3.2) uses any chosen unit vector e. Both Fourier integrals use
the factor (2π)^(−n/2). This statement is restricted to the Schwartz domain of the
proposition. It makes no extension to all fractional Sobolev functions. -/
theorem fractionalLaplacian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) {e : E} (he : ‖e‖ = 1) (f : SchwartzMap E ℂ) :
    0 < symbol s e ∧
    MemLp (laplace s e f) 2 ∧
    (∀ x, Tendsto (truncatedIntegral s e f x) (𝓝[>] 0) (𝓝 (laplace s e f x))) ∧
    angular (laplace s e f) = (fun ξ => (‖ξ‖ ^ (2*s) : ℝ) • angular f ξ) ∧
    laplace s e f = inverseAngular (fun ξ => (‖ξ‖ ^ (2*s) : ℝ) • angular f ξ) :=
  ⟨symbol_unit_pos hs hs' he, squareIntegrable hs hs' e f, principal_value hs hs' e f,
    angular_multiplier hs hs' he f⟩

#print axioms fractionalLaplacian

end NonLocalLib.Application.F7
