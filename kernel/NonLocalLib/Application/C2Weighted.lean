module

public import NonLocalLib.Kernel.RadialOrderMap

/-! # C2, weighted directional derivatives in §5.2.2 -/

public section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology
open scoped SchwartzMap LineDeriv

namespace NonLocalLib.Application.C2Weighted

open NonLocalLib.Kernel.RadialDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

-- claim: C2-P5.6@2
/-- Proposition 5.6, (5.8)–(5.10) and (5.13), pp. 24–27. For
normalized measurable radial profiles with shrinking support, both
signs converge strongly in physical L² for every H¹ tempered input.
The operator is the centered Fourier realization. It agrees almost
everywhere with the edge integral on Schwartz tests. The uncentered
plus row is identified when its odd coefficient is integrable.
The 1+s moment gives an explicit operator bound between the order-t
and order-(t−s) charts for every real t. No pointwise convergence for
arbitrary H¹ representatives or boundary problem is asserted. -/
theorem weightedLimit {K : ℝ → ℝ → ℝ} (h : Shrinking E K)
    {e : E} (he : ‖e‖ = 1) {f : 𝓢'(E, ℂ)} (hf : MemSobolev 1 2 f) :
    (∃ u v : Data E, realize 1 u = f ∧ (v : 𝓢'(E, ℂ)) = ∂_{e} f ∧
      Tendsto (fun δ => 𝓕⁻ (component (K δ) e u)) (𝓝[>] 0) (𝓝 v) ∧
      Tendsto (fun δ => -𝓕⁻ (component (K δ) e u)) (𝓝[>] 0) (𝓝 (-v))) ∧
    ∀ᶠ δ in 𝓝[>] 0,
      (∀ u v : Data E, inner ℂ (component (K δ) e u) v =
        inner ℂ u (-(component (K δ) e v))) ∧
      (∀ ψ : 𝓢(E, ℂ), ⇑(𝓕⁻ (component (K δ) e (testData 1 ψ)) : Data E) =ᵐ[volume]
        derivative (K δ) e ψ) ∧
      (Integrable (oddWeight (K δ) e) → ∀ ψ : 𝓢(E, ℂ), ∀ᵐ x,
        (∫ z, oddWeight (K δ) e z * (ψ (x + z) + ψ x)) = derivative (K δ) e ψ x) ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Integrable (moment (E := E) (K δ) s) →
        ‖orderMap (K δ) e s‖ ≤ cost E (K δ) s ∧
        ∀ (t : ℝ) (ψ : 𝓢(E, ℂ)),
          realize (t - s) (orderMap (K δ) e s (testData t ψ)) =
            realize 0 (component (K δ) e (testData 1 ψ)) := by
  refine ⟨physical_limit h he hf, ?_⟩
  filter_upwards [h] with δ hδ
  exact ⟨skew hδ.1 he, component_test hδ.1 he, plus_row hδ.1 he,
    fun _ hs hs' hm => ⟨orderMap_norm hδ.1 he hs hs' hm,
      orderMap_realize hδ.1 he hs hs' hm⟩⟩

#print axioms weightedLimit

end NonLocalLib.Application.C2Weighted
