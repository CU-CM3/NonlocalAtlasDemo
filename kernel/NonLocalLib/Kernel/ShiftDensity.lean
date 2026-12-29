module
public import NonLocalLib.Kernel.FullBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer of full volume density along limiting translations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {G U : Set E} {v x : E} {r s : ℝ}

/-- Translations that carry almost all of the set into the target. -/
def allowedShifts (G U : Set E) : Set E :=
  {v | ∀ᵐ z ∂volume, z ∈ G → z + v ∈ U}

theorem transfer_volume (hv : v ∈ closure (allowedShifts G U)) (x : E)
    (hs : s < r) :
    volume.real (G ∩ closedBall x s) ≤ volume.real (U ∩ closedBall (x+v) r) := by
  obtain ⟨w,hw,hvw⟩ := Metric.mem_closure_iff.mp hv (r-s) (sub_pos.mpr hs)
  have h : (G ∩ closedBall x s) ≤ᵐ[volume]
      ((fun z => z+w) ⁻¹' (U ∩ closedBall (x+v) r)) := by
    filter_upwards [show ∀ᵐ z ∂volume, z ∈ G → z + w ∈ U from hw] with z hz
    intro h
    refine ⟨hz h.1,mem_closedBall.mpr ?_⟩
    have h' := dist_add_add_le z w x v
    rw [dist_comm v w] at hvw
    linarith [mem_closedBall.mp h.2]
  have h' := measure_mono_ae h
  rw [measure_preimage_add_right] at h'
  exact ENNReal.toReal_mono (measure_mono (inter_subset_right (s := U)) |>.trans_lt
    measure_closedBall_lt_top).ne h'

/-- A full density point remains a full density point after any limit
of admissible translations. This also works for uncountable limits. -/
theorem fullBase.translate (hx : fullBase G x) (hv : v ∈ closure (allowedShifts G U)) :
    fullBase U (x+v) := by
  intro η hη
  obtain ⟨b,hb,hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hx η hη)
  filter_upwards [Ioo_mem_nhdsGT hb] with r hr
  have ht : Tendsto (fun s : ℝ => (1-η) * (s ^ finrank ℝ E *
      volume.real (ball (0:E) 1))) (𝓝[<] r)
      (𝓝 ((1-η)*(r ^ finrank ℝ E * volume.real (ball (0:E) 1)))) :=
    (show Continuous (fun s : ℝ => (1-η) * (s ^ finrank ℝ E *
      volume.real (ball (0:E) 1))) by fun_prop).continuousWithinAt
  rw [Measure.addHaar_real_closedBall volume _ hr.1.le]
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hr.1] with s hs
  have h := hi (show s ∈ Ioo (0:ℝ) b from ⟨hs.1,hs.2.trans hr.2⟩)
  rw [← Measure.addHaar_real_closedBall volume x hs.1.le]
  exact le_trans h (transfer_volume hv x hs.2)

#print axioms transfer_volume
#print axioms fullBase.translate

end NonLocalLib.Kernel.Slicing
