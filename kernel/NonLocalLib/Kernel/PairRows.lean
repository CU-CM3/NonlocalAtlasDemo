module
public import NonLocalLib.Kernel.ShortChords
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The measurable retained action and its enclosing bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

def Projection.pairRows (U : Set (Body d)) (q : Body d) (f : ℝ → ℝ)
    (w : Body d → V) (ε : ℝ) :=
  sectionSum U (direction q) (P.retained U (direction q) (fun i => ε*radius i) f w)

theorem Projection.pairRows_mono (hi : U ⊆ O) (q : Body d) (f : ℝ → ℝ)
    (w : Body d → V) (ε : ℝ) (p : Body d × Body d) :
    P.pairRows U q f w ε p ≤ P.pairRows O q f w ε p := by
  unfold pairRows sectionSum
  apply lintegral_mono' (Measure.restrict_mono_set _
    (show windowSet U (direction q) p ⊆ windowSet O (direction q) p from preimage_mono hi))
  intro t
  apply Set.indicator_le_indicator_of_subset (preimage_mono hi) (fun _ => bot_le)

theorem Projection.pairRows_meas (H : Potential f a b) (hU : IsOpen U)
    (hq : ‖q‖ = 1) (C : ℝ) (hj : Measurable J)
    (hw : Measurable w) (he : 0 < ε) :
    Measurable (P.pairRows U q f w ε) ∧
    (∫⁻ p, P.pairRows U q f w ε p ∂lineMeasure (bondMeasure d C J) (direction q)) =
      P.paired U C J f ε w := by
  have hm : Measurable (P.retained U (direction q) (fun i => ε*radius i) f w) :=
    P.meas_retained H hU.measurableSet (direction_meas q)
      ((measurable_const (a := ε)).mul radius_meas) hw
  refine ⟨SliceLimit.section_meas (direction_meas q) hU hm,?_⟩
  unfold pairRows
  rw [section_change (direction_meas q) (dir_unit hq) hU hm]
  exact P.paired_eq H he hU.measurableSet C hj q hw

#print axioms Projection.pairRows_mono
#print axioms Projection.pairRows_meas

end NonLocalLib.Kernel.SliceLimit
