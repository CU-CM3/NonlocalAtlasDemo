module
public import NonLocalLib.Kernel.TraceThin
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Making a countable family relatively open outside an arbitrarily small set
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

variable {ι : Type*} [Countable ι] {μ : Measure E} [IsFiniteMeasure μ]
    {f : ι → Set E} {ε : ℝ≥0∞}

theorem simultaneous_open (hf : ∀ i, MeasurableSet (f i)) (hε : ε ≠ 0) (μ : Measure E)
    [IsFiniteMeasure μ] : ∃ G : Set E, MeasurableSet G ∧ μ G < ε ∧
      ∀ i, ∃ V, IsOpen V ∧ f i ⊆ V ∧ V \ G ⊆ f i := by
  obtain ⟨a,ha,hs⟩ := ENNReal.exists_pos_sum_of_countable' hε ι
  choose V hV hVo _ hsmall using fun i =>
    (hf i).exists_isOpen_sdiff_lt (measure_ne_top μ _) (ha i).ne'
  let G := ⋃ i, V i \ f i
  have hm : MeasurableSet G := MeasurableSet.iUnion fun i => (hVo i).measurableSet.diff (hf i)
  have ht : μ G < ε :=
    ((measure_iUnion_le _).trans (tsum_le_tsum fun i => (hsmall i).le)).trans_lt hs
  refine ⟨G,hm,ht,fun i => ⟨V i,hVo i,hV i,fun x hx => ?_⟩⟩
  exact Classical.byContradiction fun h => hx.2 (mem_iUnion.mpr ⟨i,hx.1,h⟩)

#print axioms simultaneous_open

end NonLocalLib.Kernel.Slicing
