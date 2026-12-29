module
public import NonLocalLib.Application.P18PhysicalEnergy
public import NonLocalLib.Kernel.EndpointPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The signed contributions of the two endpoints in physical coordinates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}

def selected (S : Set (Body 2)) (H : Law f p a b) (k : Radial) (u : SliceField U ℝ) :=
  (univ ×ˢ S).indicator (fun y => (squareLaw H).d ((Antiplane.bonds k).strain u y))

theorem selected_mem (hU : IsOpen U) (hS : MeasurableSet S) (H : Law f p a b)
    (k : Radial) (u : SliceField U ℝ) :
    MemLp (selected S H k u) 2 ((Antiplane.bonds k).m.prod volume) := by
  let A := Antiplane.bonds k
  let : SFinite A.m := A.sfinite
  have he : (A.m.prod volume).restrict (univ ×ˢ S) = A.measure S := by
    simpa [Interaction.measure] using
      (Measure.prod_restrict (μ := A.m) (ν := volume) univ S).symm
  apply (memLp_indicator_iff_restrict (MeasurableSet.univ.prod hS).nullMeasurableSet).mpr
  rw [he]
  refine ((squareLaw H).forceLp (A.operator hU.measurableSet S u)).ae_eq ?_
  filter_upwards [A.operator_coe hU.measurableSet S u] with y hy
  rw [hy]

theorem selected_pair (hU : IsOpen U) (hS : MeasurableSet S) (H : Law f p a b)
    (k : Radial) (u v : SliceField U ℝ) :
    (∫ x, endpointForce (Antiplane.bonds k).m (selected S H k u) x * zeroOutside v x) =
      ⟪reaction hU S H k u,v⟫ := by
  let A := Antiplane.bonds k
  let : SFinite A.m := A.sfinite
  have hw : MemLp (zeroOutside v) 2 (volume : Measure (Body 2)) :=
    (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr (Lp.memLp v)
  have he : A.measure S = (A.m.prod volume).restrict (univ ×ˢ S) := by
    simpa [Interaction.measure] using (Measure.prod_restrict (μ := A.m) (ν := volume) univ S)
  rw [endpoint_pair A.finite hw (selected_mem hU hS H k u),reaction,Interaction.force]
  change _ = ∫ y, (squareLaw H).d (A.strain u y) * A.strain v y ∂A.measure S
  rw [he,← integral_indicator (MeasurableSet.univ.prod hS)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ univ ×ˢ S
  · simp only [selected,indicator_of_mem hy]
    change _ = (squareLaw H).d ((Antiplane.bonds k).strain u y) *
      (⟪(1:ℝ),zeroOutside v (y.2+y.1)-zeroOutside v y.2⟫ / Real.sqrt ‖y.1‖)
    rw [Real.inner_apply,one_mul]
  simp only [selected,indicator_of_notMem hy,zero_mul]

#print axioms selected_mem
#print axioms selected_pair

end NonLocalLib.Application.P18.ScalarSections
