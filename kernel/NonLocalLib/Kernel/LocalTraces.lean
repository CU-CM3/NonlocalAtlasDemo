module
public import NonLocalLib.Kernel.JumpSelection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localizing approximate traces without assuming a globally chosen representative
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

variable {v : E → F}
omit [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
theorem capTrace.congr_on (h : capTrace u x n c) (ho : IsOpen D) (hx : x ∈ D)
    (he : u =ᵐ[volume.restrict D] v) : capTrace v x n c := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  apply Tendsto.congr' _ h
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hε)] with r hr
  have hs : capRegion x n r ⊆ D := inter_subset_left.trans
    ((ball_subset_ball (le_of_lt hr)).trans hb)
  have hv : u =ᵐ[volume.restrict (capRegion x n r)] v :=
    he.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
  exact congrArg (fun t => t / volume.real (ball x r)) (integral_congr_ae
    (hv.mono fun y hy => congrArg (fun a => ‖a-c‖) hy))

omit [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
theorem genuineJump_congr (ho : IsOpen D) (he : u =ᵐ[volume.restrict D] v) :
    genuineJump D u = genuineJump D v := by
  ext x
  constructor <;> rintro ⟨hx,n,p,m,hn,hs,hp,hm⟩
  · exact ⟨hx,n,p,m,hn,hs,hp.congr_on ho hx he,hm.congr_on ho hx he⟩
  · exact ⟨hx,n,p,m,hn,hs,hp.congr_on ho hx he.symm,hm.congr_on ho hx he.symm⟩

omit [SecondCountableTopology F] in
theorem global_reading (ho : IsOpen D) (hi : IntegrableOn u D) :
    ∃ v : E → F, Measurable v ∧ Integrable v volume ∧ u =ᵐ[volume.restrict D] v := by
  have he := hi.integrable_indicator ho.measurableSet
  let v := he.1.mk (D.indicator u)
  have hv : D.indicator u =ᵐ[volume] v := he.1.ae_eq_mk
  refine ⟨v,he.1.stronglyMeasurable_mk.measurable,he.congr hv,?_⟩
  filter_upwards [ae_restrict_of_ae hv,ae_restrict_mem ho.measurableSet] with y hy hy'
  rwa [indicator_of_mem hy'] at hy

#print axioms capTrace.congr_on
#print axioms genuineJump_congr
#print axioms global_reading

end NonLocalLib.Kernel.Slicing
