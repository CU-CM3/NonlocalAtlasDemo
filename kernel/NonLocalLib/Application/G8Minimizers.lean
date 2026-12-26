module

public import NonLocalLib.Application.G8
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Convergence of infima and energies of approximate minimizers

The relative compactness assumption is compactness of the closure in the
given metric space. Total boundedness alone would allow a minimizer to
escape into the completion. The energies may be infinite at some points.
-/

public section

namespace NonLocalLib.Application.G8
open Filter Topology Set NonLocalLib.Kernel.Gamma
open scoped ENNReal

variable {X : Type*} [MetricSpace X]
    {F : ℕ → X → ℝ≥0∞} {G : X → ℝ≥0∞} {u : ℕ → X}

-- claim: G8-ta-2@1
/-- Calder and Slepčev, arXiv:1810.04351v2, Appendix A, pp. 33–34.
Use the two sequence inequalities of Definition A.1 on a common metric
space, with a finite competitor and relatively compact approximate
minimizers. The infima and the attained approximate energies converge
to the finite minimum. Every cluster point realizes this minimum.
Zero error specializes to exact minimizers. -/
theorem convergence_of_minimizers
    (lower : ∀ (w : ℕ → X) (x : X), Tendsto w atTop (𝓝 x) →
      G x ≤ liminf (fun n => F n (w n)) atTop)
    (upper : ∀ x, ∃ w : ℕ → X, Tendsto w atTop (𝓝 x) ∧
      limsup (fun n => F n (w n)) atTop ≤ G x)
    (finite : ∃ y, G y < ∞)
    (compact : IsCompact (closure (range u)))
    {ε : ℕ → ℝ≥0∞} (vanish : Tendsto ε atTop (𝓝 0))
    (almost : ∀ n, F n (u n) ≤ (⨅ x, F n x) + ε n) :
    (∃ x, G x = ⨅ y, G y) ∧ (⨅ y, G y) < ∞ ∧
    Tendsto (fun n => ⨅ y, F n y) atTop (𝓝 (⨅ y, G y)) ∧
    Tendsto (fun n => F n (u n)) atTop (𝓝 (⨅ y, G y)) ∧
    ∀ z, MapClusterPt z atTop u → G z = ⨅ y, G y := by
  have rel : Precompact u := from_compact compact fun n =>
    subset_closure (mem_range_self n)
  obtain ⟨⟨x, hx, least, conv⟩, all⟩ :=
    minimum lower upper finite (ε := ε) ⟨vanish, almost⟩ rel
  have eq : G x = ⨅ y, G y := le_antisymm (le_iInf least) (iInf_le G x)
  rw [eq] at hx conv
  refine ⟨⟨x, eq⟩, hx, conv, ?_, fun z hz => ?_⟩
  · have right : Tendsto (fun n => value F n + ε n) atTop (𝓝 (⨅ y, G y)) := by
      simpa using conv.add vanish
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le conv right
      (fun n => iInf_le (F n) (u n)) almost
  · exact le_antisymm (le_iInf (all z hz.tendsto_subseq)) (iInf_le G z)

#print axioms convergence_of_minimizers

end NonLocalLib.Application.G8
