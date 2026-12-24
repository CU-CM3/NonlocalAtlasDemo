module

public import NonLocalLib.Kernel.LiftEstimate
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Real NonLocalLib.Kernel.PhaseChain
open scoped ENNReal

namespace NonLocalLib.Application.F1

-- claim: F1-t2@1
/-- Theorem 2, the uniform lower bound for every measurable real lift.
The displayed quantity is the Gagliardo seminorm of order (1−ε)/2 on (−1,1).
It may be infinite. The ramp makes one complete turn over length exp(−1/ε)
and the phase identity need only hold almost everywhere. This independent
proof uses a long edge and a chain of short edges. It does not verify the
paper's auxiliary integer-concentration argument. -/
theorem liftLowerBound :
    ∃ c : ℝ, 0 < c ∧ ∀ ε ∈ Ioo (0:ℝ) (1/2), ∀ f : ℝ → ℝ,
      AEMeasurable f (volume.restrict domain) →
      (∀ᵐ x ∂volume.restrict domain,
        Complex.exp ((f x : ℂ) * Complex.I) =
          Complex.exp ((ramp (Real.exp (-1 / ε)) x : ℂ) * Complex.I)) →
      ENNReal.ofReal (c * ε ^ (-(1/2:ℝ))) ≤
        (∫⁻ x in domain, ∫⁻ y in domain,
          ENNReal.ofReal (|y-x| ^ (ε-2) * (f y - f x)^2)) ^ (1/2:ℝ) := by
  refine ⟨rate ^ (1/2:ℝ), Real.rpow_pos_of_pos rate_pos _, ?_⟩
  intro ε hε f hf hl
  exact seminorm_lower ⟨hε.1, by linarith [hε.2]⟩ hf hl

#print axioms liftLowerBound

end NonLocalLib.Application.F1
