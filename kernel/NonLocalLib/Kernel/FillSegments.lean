module
public import NonLocalLib.Kernel.ShiftDensity
public import NonLocalLib.Kernel.BorelSides
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full density along almost full intervals
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {G U : Set E} {v x : E} {a b : ℝ}

/-- The given representative contains every point at which the volume
fraction of the set tends to one. In particular, this rules out removing
a surface of zero thickness from the middle of a body. -/
def includesDensityOne (U : Set E) : Prop := ∀ x, fullBase U x → x ∈ U

theorem shift_from_ae {e : E} (hab : a < b)
    (h : ∀ᵐ t : ℝ, t ∈ Ioo a b → t • e ∈ allowedShifts G U) :
    ∀ t ∈ Icc a b, t • e ∈ closure (allowedShifts G U) := by
  have hd := Measure.dense_of_ae h
  have hi : Ioo a b ⊆ (fun t : ℝ => t • e) ⁻¹' closure (allowedShifts G U) := by
    intro t ht
    change t • e ∈ closure (allowedShifts G U)
    apply _root_.mem_closure_iff.mpr
    intro V hV hv
    obtain ⟨s,hg,hs⟩ := hd.exists_mem_open (isOpen_Ioo.inter (hV.preimage
      (show Continuous (fun u : ℝ => u • e) by fun_prop))) ⟨t,ht,hv⟩
    exact ⟨s • e,hs.2,hg hs.1⟩
  have hc := closure_minimal hi (isClosed_closure.preimage
    (show Continuous (fun t : ℝ => t • e) by fun_prop))
  rw [closure_Ioo hab.ne] at hc
  exact fun _ ht => hc ht

theorem fills_segment (hU : IsOpen U) (hi : includesDensityOne U) (hab : a < b) (e : E) :
    ∀ᵐ y ∂volume, (∀ᵐ t : ℝ, t ∈ Ioo a b → y + t • e ∈ U) →
      ∀ t ∈ Icc a b, y + t • e ∈ U := by
  let G := {y | ∀ᵐ t : ℝ, t ∈ Ioo a b → y + t • e ∈ U}
  have hm : MeasurableSet {p : E × ℝ | p.2 ∈ Ioo a b → p.1 + p.2 • e ∈ U} :=
    (measurableSet_Ioo.preimage measurable_snd).imp
      (hU.measurableSet.preimage (measurable_fst.add (measurable_snd.smul measurable_const)))
  have hg : MeasurableSet G := ae_section_set hm
  have ha : ∀ᵐ y ∂volume, ∀ᵐ t : ℝ, y ∈ G → t ∈ Ioo a b → y + t • e ∈ U := by
    refine .of_forall fun y => ?_
    by_cases hy : y ∈ G
    · exact (show ∀ᵐ t : ℝ, t ∈ Ioo a b → y + t • e ∈ U from hy).mono fun _ ht _ => ht
    exact .of_forall fun _ hh => (hy hh).elim
  have hs : ∀ᵐ t : ℝ, t ∈ Ioo a b → t • e ∈ allowedShifts G U := by
    have h := (Measure.ae_ae_comm (p := fun y t => y ∈ G → t ∈ Ioo a b → y + t • e ∈ U)
      ((hg.preimage measurable_fst).imp hm)).mp ha
    exact h.mono fun _ ht ht' => ht.mono fun _ hy h' => hy h' ht'
  filter_upwards [fullBase_ae G] with y hy h t ht
  exact hi _ ((hy h).translate (shift_from_ae hab hs t ht))

#print axioms shift_from_ae
#print axioms fills_segment

end NonLocalLib.Kernel.Slicing
