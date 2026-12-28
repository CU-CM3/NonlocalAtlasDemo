module

public import NonLocalLib.Application.H3FifthBlocks
public import NonLocalLib.Application.H3FifthOrthant
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Uniform tails of the normalized spatial sums from weak attraction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Spatial
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {m n k : ℕ}
variable [CompleteSpace E] {V : W → E} {η : ℝ≥0∞}


theorem marginal_tight (h : TendstoInDistribution Y atTop V (fun _ => P) Q) (he : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, P {ω | R < ‖Y n ω‖} < η := by
  let μ (n : ℕ) : ProbabilityMeasure E :=
    (P.map (Y n)).toProbabilityMeasure
  have hk : IsCompact (closure (Set.range μ)) :=
    h.tendsto.isCompact_insert_range.closure_of_subset (subset_insert _ _)
  have ht := tendsto_measure_norm_gt_of_isTightMeasureSet
    (isTightMeasureSet_of_isCompact_closure hk)
  obtain ⟨R,hR,hδ⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (gt_mem_nhds he))).exists
  refine ⟨R,hR,?_⟩
  intro n
  have hm : P {ω | R < ‖Y n ω‖} = P.map (Y n) {x | R < ‖x‖} :=
    (Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n)
      (measurableSet_lt measurable_const measurable_id.norm)).symm
  rw [hm]
  apply lt_of_le_of_lt _ hδ
  exact le_iSup₂_of_le (P.map (Y n)) ⟨μ n,Set.mem_range_self n,rfl⟩ le_rfl

#print axioms marginal_tight

end Spatial

end NonLocalLib.Application.H3Fifth
