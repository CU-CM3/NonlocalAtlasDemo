module

public import NonLocalLib.Application.I6FifthSheet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lebesgue measure along the fibres of a Lipschitz graph
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet
variable (U : Sheet d)

open Measure

def verticalMeasure (s : Set (Plane d)) :=
  (volume.restrict (U.foot ⁻¹' (s ∩ U.patch))).map U.level

theorem vertical_apply (s : Set (Plane d)) {J : Set ℝ} (hJ : MeasurableSet J) :
    U.verticalMeasure s J = volume (U.level ⁻¹' J ∩ U.foot ⁻¹' (s ∩ U.patch)) := by
  rw [verticalMeasure,map_apply U.cont.measurable hJ,restrict_apply (U.cont.measurable hJ)]

instance vertical_finite (s : Set (Plane d)) : IsFiniteMeasureOnCompacts (U.verticalMeasure s) := by
  constructor
  intro J hJ
  rw [U.vertical_apply s hJ.measurableSet]
  exact (measure_mono (show U.level ⁻¹' J ∩ U.foot ⁻¹' (s ∩ U.patch) ⊆ U.band J from fun _ hx => ⟨hx.2.2,hx.1⟩)).trans_lt
    (U.band_compact hJ).measure_lt_top

instance invariant (s : Set (Plane d)) : IsAddLeftInvariant (U.verticalMeasure s) := by
  constructor
  intro t
  ext J hJ
  have hm : Measurable (fun z : ℝ => t+z) := measurable_const.add measurable_id
  rw [map_apply hm hJ,U.vertical_apply s (hm hJ),U.vertical_apply s hJ]
  have eq : U.level ⁻¹' ((fun z : ℝ => t+z) ⁻¹' J) ∩ U.foot ⁻¹' (s ∩ U.patch) =
      (fun x => t • U.v + x) ⁻¹' (U.level ⁻¹' J ∩ U.foot ⁻¹' (s ∩ U.patch)) := by
    ext x
    change (t + U.level x ∈ J ∧ U.foot x ∈ s ∩ U.patch) ↔
      U.level (t • U.v + x) ∈ J ∧ U.foot (t • U.v + x) ∈ s ∩ U.patch
    rw [add_comm (t • U.v),U.vertical,U.foot_shift,add_comm t]
  rw [eq,measure_preimage_add]

theorem vertical_eq (s : Set (Plane d)) :
    U.verticalMeasure s = U.verticalMeasure s (Icc 0 1) • volume := by
  have he := isAddLeftInvariant_eq_smul (U.verticalMeasure s) volume
  have hu := congrArg (fun m : Measure ℝ => m (Icc 0 1)) he
  simp only [smul_apply,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,
    ENNReal.smul_def,smul_eq_mul,mul_one] at hu
  rw [hu]
  exact he

#print axioms vertical_eq

end Sheet

end NonLocalLib.Application.I6.Graded.Fifth
