module

public import NonLocalLib.Kernel.BesselScale

/-!
# C9 · Bessel potentials at exponent two

The Fourier identification of g_s in §2 is used as the definition of
the L² potential. This retains the angular factor 2π when ξ is in cycles.
-/

public section

open MeasureTheory FourierTransform Real
open scoped SchwartzMap ComplexConjugate

namespace NonLocalLib.Application.C9Potential

open NonLocalLib.Kernel.BesselScale
open NonLocalLib.Kernel.RadialDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

-- claim: C9-t2-2@1
/-- Theorem 2.2(a–c), PDF p. 11, at p = 2. Use the Fourier
description of the Bessel potential given just above Definition 2.1.
Compactly supported smooth tests are dense in the weighted L² chart.
Each continuous linear functional has a unique opposite-order
representative of its norm, with the complex pairing on conjugate
tests. Lowering the order preserves the distribution and contracts
the norm. The Fourier transform of the kernel in §2 is supplied by
the definition. Other exponents and parts (d–g) are outside this step. -/
theorem hilbertScale (s : ℝ) :
    (∀ φ : 𝓢(E, ℂ), decode (2 * π) s (tests (2 * π) s φ) = (φ : 𝓢'(E, ℂ))) ∧
    Dense (tests (E := E) (2 * π) s '' {φ | HasCompactSupport (φ : E → ℂ)}) ∧
    (∀ L : StrongDual ℂ (Data E), ∃! w : Data E, ‖w‖ = ‖L‖ ∧
      ∀ φ : 𝓢(E, ℂ),
        decode (2 * π) (-s) w (conjugateTest φ) = conj (L (tests (2 * π) s φ))) ∧
    ∀ t : ℝ, t ≤ s → ∃ M : Data E →L[ℂ] Data E, ‖M‖ ≤ 1 ∧
      ∀ w, decode (2 * π) t (M w) = decode (2 * π) s w :=
  ⟨decode_tests _ _, compact_dense _ _, represent _ _, fun _ ht => lower _ ht⟩

#print axioms hilbertScale

end NonLocalLib.Application.C9Potential
