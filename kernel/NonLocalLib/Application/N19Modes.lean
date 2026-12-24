module

public import NonLocalLib.Kernel.ExtensionSpectrum
public import NonLocalLib.Kernel.ExtensionLayer

/-!
# N19 · Spectral proof steps for the weighted extension

The eigenvalue sequence is positive. All results below are in spectral
coordinates, with an independently constructed Gamma-integral vertical
mode instead of a Bessel-function representation.
-/

public section

open NonLocalLib.Kernel NonLocalLib.Kernel.Extension MeasureTheory Set Filter Topology

namespace NonLocalLib.Application.N19Modes

variable {s : ℝ} {e u f : ℕ → ℝ}

-- claim: N19-t2-6@1
/-- Theorem 2.6 and (2.23)–(2.25), (2.31), pp. 9–11. Construct every
vertical mode, verify its boundary values and weighted harmonic equation,
derive the exact Gamma normalization and prove convergence of the conormal
flux to the spectral fractional Laplacian in the weighted dual square
norm. This assumes a positive spectral resolution. Realization of the
horizontal eigenbasis and weak solution on the cylinder is separate. -/
theorem conormalLimit (hs : s ∈ Ioo (0 : ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : Extension.Finite s e u) :
    (∀ n, mode s (e n) 0 = 1 ∧ Tendsto (mode s (e n)) atTop (𝓝 0) ∧
      ∀ y > 0, HasDerivAt (fun t : ℝ => t ^ (1 - 2 * s) * deriv (mode s (e n)) t)
        (e n * y ^ (1 - 2 * s) * mode s (e n) y) y) ∧
    (∀ y > 0, Summable (Extension.error s e u y)) ∧
    Tendsto (fun y => ∑' n, Extension.error s e u y n) (𝓝[>] 0) (𝓝 0) :=
  ⟨fun n => ⟨mode_value hs.1 _, mode_at_top hs.1 (he n),
    fun _ hy => harmonic hs (he n) hy⟩, flux_strong hs he hu⟩

#print axioms conormalLimit

-- claim: N19-t2-7@2
/-- Theorem 2.7, identity (2.37), pp. 11–13. Integrate the mode energy
by the improper fundamental theorem and sum the horizontal and mixed
energies to obtain the exact factor d_s. The expression is in spectral
coordinates after Parseval. The spatial Parseval identities, estimate of
the pure vertical derivative and full-domain H² statement at s = 1/2
are outside this step. -/
theorem mixedEnergy (hs : s ∈ Ioo (0 : ℝ) 1) (he : ∀ n, 0 < e n)
    (hf : Extension.Finite (1 - s) e f) :
    (∀ n, IntegrableOn (density s (e n)) (Ioi 0)) ∧
    Summable (horizontal s e f) ∧
    (∑' n, horizontal s e f n) = constant s * ∑' n, e n ^ (1 - s) * f n ^ 2 :=
  ⟨fun n => (energy hs (he n)).1, energy_sum hs he hf⟩

#print axioms mixedEnergy

-- claim: N19-t2-9@2
/-- Theorem 2.9, pp. 13–14, only (2.43). On every layer, prove the
weighted vertical second derivative bound in spectral coordinates.
The proof estimates the Gamma profiles uniformly at every positive
height and sums against the square-summable load coefficients.
The horizontal and mixed derivative estimate (2.42) is not covered.
The spatial Parseval representation remains a separate input. -/
theorem layerBound (hs : s ∈ Ioo (0 : ℝ) 1) (he : ∀ n, 0 < e n)
    {a b β δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 < δ)
    (exp : δ = β - 2 * (1 - 2 * s) - 1) (hf : Summable (fun n => f n ^ 2)) :
    (∀ n, IntegrableOn (vertical s β (e n) (f n)) (Ioc a b)) ∧
    Summable (fun n => ∫ y in Ioc a b, vertical s β (e n) (f n) y) ∧
    (∑' n, ∫ y in Ioc a b, vertical s β (e n) (f n) y) ≤
      verticalConstant s ^ 2 * ((b ^ δ - a ^ δ) / δ) * ∑' n, f n ^ 2 :=
  ⟨fun n => (layer hs (he n) ha hab hd exp (f n)).1, layers hs he ha hab hd exp hf⟩

#print axioms layerBound

end NonLocalLib.Application.N19Modes
