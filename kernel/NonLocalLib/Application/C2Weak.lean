module

public import NonLocalLib.Kernel.RadialWeak
public import NonLocalLib.Kernel.RadialPairing

/-!
# C2, the scalar heterogeneous divergence limit on actual physical tests

The pairing is linear in the trial field and conjugate linear in the test.
The measure is volume on the whole space. The sign is fixed by placing the
negative gradient inside the outer weighted divergence.
-/

public section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology
open scoped SchwartzMap LineDeriv

namespace NonLocalLib.Application.C2Weak

open NonLocalLib.Kernel.RadialDerivative
open NonLocalLib.Kernel.RadialDerivative.Weak

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]

theorem distribution_test (P : Frame E ι) (A : ι → ι → Coeff E) (u : Data E)
    (φ : 𝓢(E, ℂ)) :
    action P A u (conjugateTest φ) = inner ℂ (𝓕⁻ (testData 1 φ)) (potential P A u) := by
  rw [potential, inner_inv, action, realize_neg_eval]

theorem test_formula {k : ℝ → ℝ} (hk : NonLocalLib.Kernel.Isotropic.Profile E k)
    (b : OrthonormalBasis ι ℝ E) (A : ι → ι → Coeff E) (u : Data E) (φ : 𝓢(E, ℂ)) :
    action (axes b k) A u (conjugateTest φ) =
      ∫ x, ∑ i, inner ℂ (derivative k (b i) φ x)
        (∑ j, A i j x * derivative k (b j) (physical u) x) := by
  rw [distribution_test, ← weak_action hk]
  apply integral_congr_ae
  have he (i : ι) :
      derivative k (b i) (physical (testData 1 φ)) =ᵐ[volume] derivative k (b i) φ :=
    (integral_component_ae hk (b.orthonormal.1 i) (testData 1 φ)).symm.trans
      (component_test hk (b.orthonormal.1 i) φ)
  filter_upwards [ae_all_iff.mpr he] with x hx
  simp only [term, hx]

-- claim: C2-C5.5@2
/-- Corollary 5.5, first composition in (5.15), p. 28. For any H¹
input, identify the physical gradient, the flux with a spatially
varying L∞ tensor, and the limiting negative divergence. Prove strong
L² convergence of the order-minus-one Bessel potentials. The residual
acts on conjugated Schwartz tests by the integral of two centered
gradients with the tensor between them. These weak forms converge
uniformly over H¹ tests of norm at most one for each fixed input.
This supplement concerns the scalar divergence on the whole space.
It imposes no ellipticity and asserts no convergence of solutions. -/
theorem physicalDivergence {K : ℝ → ℝ → ℝ} (h : Shrinking E K)
    (b : OrthonormalBasis ι ℝ E) (A : ι → ι → Coeff E)
    {f : 𝓢'(E, ℂ)} (hf : MemSobolev 1 2 f) :
    ∃ u : Data E, (physical u : 𝓢'(E, ℂ)) = f ∧
      (∀ i, (gradient (tangent b) u i : 𝓢'(E, ℂ)) = ∂_{b i} f) ∧
      (∀ i, ⇑(flux (tangent b) A u i) =ᵐ[volume] fun x =>
        ∑ j, A i j x * gradient (tangent b) u j x) ∧
      action (tangent b) A u = -(∑ i, ∂_{b i} (flux (tangent b) A u i : 𝓢'(E, ℂ))) ∧
      (∀ P : Frame E ι, besselPotential E ℂ (-1) (action P A u) =
        (potential P A u : 𝓢'(E, ℂ))) ∧
      Tendsto (fun δ => potential (axes b (K δ)) A u)
        (𝓝[>] 0) (𝓝 (potential (tangent b) A u)) ∧
      (∀ᶠ δ in 𝓝[>] 0, ∀ φ : 𝓢(E, ℂ),
        action (axes b (K δ)) A u (conjugateTest φ) =
          ∫ x, ∑ i, inner ℂ (derivative (K δ) (b i) φ x)
            (∑ j, A i j x * derivative (K δ) (b j) (physical u) x)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] 0, ∀ v : Data E, ‖v‖ ≤ 1 →
        ‖(∫ x, ∑ i, term b (K δ) A u v i x) -
          (∫ x, ∑ i, localTerm b A u v i x)‖ < ε := by
  obtain ⟨u, hu⟩ := exists_data hf
  have hp := (physical_realize u).trans hu
  refine ⟨u, hp, ?_, flux_ae _ A u, action_local b A u, fun P => action_bessel P A u,
    potential_limit h b A u, h.mono fun _ hk => test_formula hk.1 b A u,
    uniform h b A u⟩
  intro i
  rw [gradient_local, hp]

#print axioms physicalDivergence

end NonLocalLib.Application.C2Weak
