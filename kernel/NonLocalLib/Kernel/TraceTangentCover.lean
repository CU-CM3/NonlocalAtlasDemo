module
public import NonLocalLib.Kernel.TangentOutside
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Countable tangent cover up to a null set for an arbitrary finite Borel measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}
variable {L K σ δ : ℝ} {P : Set E}
variable {F : Type*} [NormedAddCommGroup F] {u : E → F} {c : F}

variable {b : F} {m y z : E} {a t : ℝ}

variable [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
variable {p q : F}
open TopologicalSpace
variable (R : RecordedTraces J u)

theorem RecordedTraces.tangent_pieces (hu : Measurable u) (hi : Integrable u volume)
    (μ : Measure E) [IsFiniteMeasure μ] :
    ∃ C : ℕ → Set E, (∀ i, Tangent (C i) R.N) ∧ (⋃ i, C i) ⊆ J ∧ μ (J \ ⋃ i, C i) = 0 := by
  obtain ⟨a,_,ha,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose G _ hG htan using fun n => R.tangent_outside hu hi μ
    (ENNReal.ofReal_pos.mpr (ha n)).ne'
  refine ⟨fun i => J \ G i,htan,iUnion_subset (fun _ => sdiff_subset),?_⟩
  have hb (n : ℕ) : μ (J \ ⋃ i, J \ G i) ≤ ENNReal.ofReal (a n) := by
    apply le_trans _ (hG n).le
    exact measure_mono fun x hx => Classical.byContradiction fun h =>
      hx.2 (mem_iUnion.mpr ⟨n,hx.1,h⟩)
  have hs := ge_of_tendsto (ENNReal.tendsto_ofReal ht) (Eventually.of_forall hb)
  rw [ENNReal.ofReal_zero] at hs
  exact nonpos_iff_eq_zero.mp hs

#print axioms RecordedTraces.tangent_pieces

end NonLocalLib.Kernel.Slicing
