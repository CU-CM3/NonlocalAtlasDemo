module

public import NonLocalLib.Application.I6FifthVertical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph measure and the product law in each local coordinate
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

open Measure MeasurableSpace

def face := (volume.restrict (U.tube 1)).map U.foot

instance face_finite : IsFiniteMeasure U.face := by
  have h : IsFiniteMeasure (volume.restrict (U.tube 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (U.tube_compact 1).measure_lt_top⟩
  unfold face
  infer_instance

theorem face_ae : ∀ᵐ z ∂U.face, z ∈ U.patch := by
  apply (ae_map_iff U.foot_cont.measurable.aemeasurable U.compact.measurableSet).mpr
  exact (ae_restrict_mem (U.tube_compact 1).measurableSet).mono fun _ hx => hx.1

theorem face_eq {s : Set (Plane d)} (hs : MeasurableSet s) :
    U.face s = U.verticalMeasure s (Icc 0 1) := by
  rw [face,map_apply U.foot_cont.measurable hs,restrict_apply (U.foot_cont.measurable hs),
    U.vertical_apply _ measurableSet_Icc]
  congr 1
  ext x
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

theorem tube_rectangle (δ : ℝ) {s : Set (Plane d)} (hs : MeasurableSet s)
    {J : Set ℝ} (hJ : MeasurableSet J) :
    (volume.restrict (U.tube δ)).map U.graph (s ×ˢ J) =
      U.face s * volume.restrict (Icc 0 δ) J := by
  rw [map_apply U.graph_cont.measurable (hs.prod hJ),
    restrict_apply (U.graph_cont.measurable (hs.prod hJ)),restrict_apply hJ,U.face_eq hs]
  have he : U.graph ⁻¹' (s ×ˢ J) ∩ U.tube δ =
      U.level ⁻¹' (J ∩ Icc 0 δ) ∩ U.foot ⁻¹' (s ∩ U.patch) := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.2,h.2.2⟩,h.1.1,h.2.1⟩,
      fun h => ⟨⟨h.2.1,h.1.1⟩,h.2.2,h.1.2⟩⟩
  rw [he,← U.vertical_apply _ (hJ.inter measurableSet_Icc)]
  exact congrArg (fun μ : Measure ℝ => μ (J ∩ Icc 0 δ)) (U.vertical_eq s)

theorem tube_law (δ : ℝ) : U.face.prod (volume.restrict (Icc 0 δ)) =
    (volume.restrict (U.tube δ)).map U.graph :=
  prod_eq_generateFrom generateFrom_measurableSet generateFrom_measurableSet
    isPiSystem_measurableSet isPiSystem_measurableSet
    U.face.toFiniteSpanningSetsIn (volume.restrict (Icc 0 δ)).toFiniteSpanningSetsIn
    (fun _ hs _ hJ => U.tube_rectangle δ hs hJ)

#print axioms tube_law

end Sheet

end NonLocalLib.Application.I6.Graded.Fifth
