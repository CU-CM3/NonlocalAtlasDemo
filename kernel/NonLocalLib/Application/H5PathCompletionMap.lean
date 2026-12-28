module

public import NonLocalLib.Application.H5PathConditioning
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Testing a function on the completed probability space

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
Forgetting the completion preserves a measure and its restrictions
to the original measurable sets. Observed fields can be completed
under the same probability without changing these tests.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal


variable {Ω : Type*} {m : MeasurableSpace Ω} [a : MeasurableSpace Ω]
    {P : Measure Ω} {x y : Ω → ℝ} {C : ℝ}

def rawMap (P : Measure Ω) : NullMeasurableSpace Ω P → Ω := fun p => p

@[instance_reducible]
def completedInfo (P : Measure Ω) (m : MeasurableSpace Ω) :
    MeasurableSpace (@NullMeasurableSpace Ω a P) :=
  eventuallyMeasurableSpace m (ae P)

theorem rawMap_meas (P : Measure Ω) : Measurable (rawMap P) :=
  fun _ h => h.nullMeasurableSet

theorem rawMap_law (P : Measure Ω) : P.completion.map (rawMap P) = P := by
  ext E hE
  rw [Measure.map_apply (rawMap_meas P) hE]
  rfl

theorem rawMap_integral (P : Measure Ω) {D : Set Ω} (hD : MeasurableSet D)
    (hx : Measurable x) :
    (∫ p in rawMap P ⁻¹' D, (x ∘ rawMap P) p ∂P.completion) = ∫ p in D, x p ∂P := by
  have he : (P.completion.restrict (rawMap P ⁻¹' D)).map (rawMap P) = P.restrict D := by
    rw [← Measure.restrict_map (rawMap_meas P) hD,rawMap_law]
  rw [← he,integral_map (rawMap_meas P).aemeasurable hx.aestronglyMeasurable]
  rfl

theorem complete_le (P : Measure Ω) (hm : m ≤ a) :
    completedInfo P m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) := by
  rintro E ⟨D,hd,hD⟩
  exact ⟨D,hm _ hd,hD⟩

theorem observed_after_completion (P : Measure Ω) (hy : Measurable[m] y) :
    Measurable[completedInfo P m] (y ∘ rawMap P) :=
  fun _ h => ⟨_,hy h,EventuallyEqSet.rfl⟩

#print axioms rawMap_integral

end NonLocalLib.Application.H5Path
