module

public import NonLocalLib.Kernel.ExtensionSpectrum

/-!
# I6 · The extension for a distributed fractional control
-/

public section

open NonLocalLib.Kernel NonLocalLib.Kernel.Extension Set Filter Topology

namespace NonLocalLib.Application.I6Modes

-- claim: I6-t2-2@1
/-- Theorem 2.2 and the control formulation (2.9)–(2.12), pp. 5–6.
For each source in the negative spectral space construct the trace by
spectral inversion. Its canonical harmonic extension has a conormal
flux converging against every positive-order test to d_s times the source.
The proof supplies absolute convergence of the pairings. Passing between
the eigenbasis and the original elliptic operator on Ω is still required. -/
theorem controlTrace {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {e f : ℕ → ℝ} (he : ∀ n, 0 < e n) (hf : Extension.Finite (-s) e f) :
    ∃ u : ℕ → ℝ, Extension.Finite s e u ∧ action s e u = f ∧
      (∀ n, ∀ y > 0, HasDerivAt (fun t : ℝ => t ^ (1 - 2 * s) * deriv (mode s (e n)) t)
        (e n * y ^ (1 - 2 * s) * mode s (e n) y) y) ∧
      ∀ v : ℕ → ℝ, Extension.Finite s e v →
        Summable (fun n => f n * v n) ∧
        (∀ y > 0, Summable (fun n => conormal s e u y n * v n)) ∧
        Tendsto (fun y => ∑' n, conormal s e u y n * v n) (𝓝[>] 0)
          (𝓝 (constant s * ∑' n, f n * v n)) := by
  have hu := inverse_finite s he hf
  refine ⟨Extension.inverse s e f, hu, inverse_action s he f,
    fun n _ hy => harmonic hs (he n) hy, fun v hv => ?_⟩
  simpa only [inverse_action s he f] using paired_limit hs he hu hv

#print axioms controlTrace

end NonLocalLib.Application.I6Modes
