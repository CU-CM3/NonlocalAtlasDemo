module

public import NonLocalLib.Kernel.TrajectoryWeak
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weak extraction in arbitrary real Hilbert spaces

Work on the closed span of the sequence. All tests in the full space
restrict to orthogonal projections on that span.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.SequenceSpan

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open TopologicalSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

theorem weak_subsequence (v : ℕ → X) {C : ℝ} (hc : ∀ n, ‖v n‖ ≤ C) :
    ∃ (w : X) (φ : ℕ → ℕ), StrictMono φ ∧ ‖w‖ ≤ C ∧
      ∀ y : X, Tendsto (fun n => ⟪v (φ n), y⟫) atTop (𝓝 ⟪w, y⟫) := by
  let W := (Submodule.span ℝ (range v)).topologicalClosure
  have hs : IsSeparable (W : Set X) := (countable_range v).isSeparable.span.closure
  have : SeparableSpace W := hs.separableSpace
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let q : ℕ → W := fun n => ⟨v n,subset_closure
    (Submodule.subset_span (mem_range_self n) : v n ∈ Submodule.span ℝ (range v))⟩
  obtain ⟨w,φ,hφ,hw,ht⟩ := Trajectory.weak_subsequence q hc
  refine ⟨w.val,φ,hφ,hw,fun y => ?_⟩
  simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using
    ht (W.orthogonalProjectionOnto y)

end NonLocalLib.Kernel.SequenceSpan
