module

public import NonLocalLib.Application.H4FifthRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The exact fractional equation and space-time regularity of the expansion
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real
namespace Modes
variable {D : Type*} [TopologicalSpace D] {x : D → V} {μ : ℕ → ℝ}
    {f : ℕ → D → ℝ} {u : D → ℝ}

namespace Data

variable (h : Data μ f)

theorem caputo (H : Stable P U β) (z : D) (ht : 0 < t) :
    let d := fun s => h.rate P U β (s,z)
    IntervalIntegrable (fun r => kernel β r • d (t-r)) volume 0 t ∧
      conv (kernel β) d t = h.applied P U (t,z) := by
  obtain ⟨_,_,hi,he,_⟩ := (H.fractional (action h.nonneg) (h.graph_at z)).2.2.2.2 t ht
  let d := slope P U β (orbit (heatFlow μ h.nonneg) (h.field z))
  have hh : IntervalIntegrable (fun r => total (kernel β r • d (t-r))) volume 0 t :=
    ⟨total.integrable_comp hi.1,total.integrable_comp hi.2⟩
  refine ⟨by simpa only [map_smul,d,rate] using hh,?_⟩
  change _ = total (mix P U (orbit (heatFlow μ h.nonneg) (h.field z)) t)
  rw [← he,conv,conv,← total.intervalIntegral_comp_comm hi]
  simp only [map_smul,rate]

-- claim: H4-t3-1@1
/-- For the entire eigenfunction expansion, prove the growth bound
and all space-time continuity requirements in the definition on p. 987,
with the spatial operator acting spectrally. No sum of supremum norms
is postulated. Each boundary point has zero trace term by term. -/
theorem regularity [CompactSpace D] (H : Stable P U β) :
    let u := h.solution P U
    let v := h.applied P U
    let d := h.rate P U β
    Continuous u ∧ Continuous v ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ p, |u p| ≤ M ∧ |v p| ≤ M) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ × D, 0 < p.1 → |d p| ≤ C*p.1^(β-1)) ∧
      (∀ z, u (0,z) = ∑' n, f n z) ∧
      (∀ z, (∀ n, f n z = 0) → ∀ t, u (t,z) = 0) ∧
      ∀ t > 0, ∀ z, ContinuousAt d (t,z) ∧
        HasDerivAt (fun s => u (s,z)) (d (t,z)) t ∧
        IntervalIntegrable (fun r => kernel β r • d (t-r,z)) volume 0 t ∧
        conv (kernel β) (fun s => d (s,z)) t = v (t,z) :=
  ⟨h.state_cont H,h.applied_cont H,h.bounded H,h.rate_bound H,
    fun z => (h.initial H z).1,fun _ hz t => (h.trace H hz t).1,
    fun _ ht z => ⟨h.rate_cont H ht,h.rate_deriv H z ht,h.caputo H z ht⟩⟩

#print axioms regularity

end Data
end Modes

end NonLocalLib.Application.H4.Fifth
