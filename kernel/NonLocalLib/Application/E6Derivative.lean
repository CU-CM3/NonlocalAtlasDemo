module

public import NonLocalLib.Kernel.TimeScaling
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity

/-!
# E6 · Uniform L¹ control after a positive waiting time

The last estimate in Theorem 8.1 (pp. 22–23) for nonlinear powers.
The time-increment bound follows from homogeneity and contraction.
-/

public section
namespace NonLocalLib.Application.E6
open NonLocalLib.Kernel.TimeScaling MeasureTheory Filter Set

-- claim: E6-t8-1@1
/-- Uniform control on the positive-time tail for m ≠ 1, provided the
representative has pointwise derivatives almost everywhere in space
at almost every such time. The derivation of this regularity from a
Radon measure and the identification of the weak derivative remain open. -/
theorem uniformTimeBound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : ℝ → Lp ℝ 1 μ → Lp ℝ 1 μ} {f : Lp ℝ 1 μ} {u g : ℝ → X → ℝ} {m τ : ℝ}
    (H : Law S f m) (hm : m ≠ 1) (ht : 0 < τ)
    (rep : ∀ s, u s =ᵐ[μ] S s f)
    (diff : ∀ᵐ t ∂volume.restrict (Ioi τ),
      ∀ᵐ x ∂μ, HasDerivAt (fun s => u s x) (g t x) t) :
    ∀ᵐ t ∂volume.restrict (Ioi τ),
      Integrable (g t) μ ∧ (∫ x, |g t x| ∂μ) ≤ 2*‖f‖ / (|m-1| * τ) := by
  filter_upwards [diff,ae_restrict_mem (μ := volume) measurableSet_Ioi] with t h he
  have hτ : τ < t := he
  have row := derivative H hm (ht.trans hτ) rep h
  have mp := abs_pos.mpr (sub_ne_zero.mpr hm)
  exact ⟨row.1,row.2.trans (div_le_div_of_nonneg_left (by positivity)
    (mul_pos mp ht) (mul_le_mul_of_nonneg_left hτ.le mp.le))⟩

#print axioms uniformTimeBound

end NonLocalLib.Application.E6
