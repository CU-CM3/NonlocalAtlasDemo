module

public import NonLocalLib.Application.B7FlowTime
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Strong measurability from fixed-vector distance tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators


open TopologicalSpace

theorem measurable_distances {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : ℝ → Y}
    (h : ∀ y, Measurable fun t => dist (f t) y) : Measurable f := by
  apply measurable_of_isOpen
  intro s hs
  choose r hr hs' using fun x : s => Metric.isOpen_iff.mp hs x x.property
  let b (x : s) := ball (x:Y) (r x)
  obtain ⟨I,hc,he⟩ := isOpen_iUnion_countable b fun _ => isOpen_ball
  have e : (⋃ x ∈ I, b x) = s := by
    rw [he]
    exact (iUnion_subset hs').antisymm fun y hy =>
      mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (hr ⟨y,hy⟩)⟩
  suffices MeasurableSet (f ⁻¹' (⋃ x ∈ I, b x)) by rwa [e] at this
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion hc fun x _ =>
    measurableSet_lt (h x) (measurable_const (a := r x))

theorem acting_meas {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SecondCountableTopology Y] (W : ℝ → Y →L[ℝ] Y)
    (h : ∀ u v, Measurable fun t => dist (W t u) v) {g : ℝ → Y} (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun t => W t (g t)) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hf : Measurable (Function.uncurry fun (u : Y) (t : ℝ) => W t u) :=
    measurable_uncurry_of_continuous_of_measurable (fun t => (W t).continuous)
      (fun u => measurable_distances (h u))
  exact (hf.comp (hg.measurable.prodMk measurable_id)).stronglyMeasurable

end NonLocalLib.Application.B7.Flow
