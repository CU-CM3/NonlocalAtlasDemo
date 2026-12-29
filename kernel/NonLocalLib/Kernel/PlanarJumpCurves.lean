module
public import NonLocalLib.Kernel.PlanarArc
public import NonLocalLib.Kernel.GenuineGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Countably many parametrized rectifiable arcs cover every genuine planar jump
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

variable {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
  [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] {u : E → F}

/-- No exceptional set is discarded. Only the portions of the arcs
which are actual jumps are counted when computing the fracture energy. -/
def arcCover (J : Set E) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∃ C : Set (ℝ → E), C.Countable ∧
    (∀ γ ∈ C, Function.Injective γ ∧ LipschitzWith 2 γ) ∧
    J ⊆ ⋃ γ ∈ C, γ '' Icc (-L) L

theorem jump_arc_cover (hd : finrank ℝ E = 2) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hi : IntegrableOn u D) :
    arcCover (genuineJump D u) := by
  obtain ⟨v,hm,hv,he⟩ := global_reading ho hi
  obtain ⟨R⟩ := record_jumps ho.measurableSet hm hv
  rw [genuineJump_congr ho he]
  let A := R.band (1/2)
  let I := {i : BandIndex // (A i).Nonempty}
  have h (i : I) : ∃ γ : ℝ → E, Function.Injective γ ∧ LipschitzWith 2 γ ∧
      ∀ x ∈ A i.val, ∃ t, |t| ≤ ‖x‖ ∧ γ t = x := by
    obtain ⟨x,hx⟩ := i.property
    have hn := (R.data x hx.1).1
    exact secant_arc hd hn (fun _ hy _ hz =>
      R.band_flat hv (by norm_num) (by norm_num) hx hy hz)
  choose γ hin hl hγ using h
  obtain ⟨M,hM⟩ := hb.exists_norm_le
  let L := max M 1
  refine ⟨L,lt_of_lt_of_le zero_lt_one (le_max_right _ _),range γ,countable_range γ,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨hin i,hl i⟩
  intro x hx
  obtain ⟨i,hx'⟩ := R.in_band (by norm_num : (0:ℝ) < 1/2) hx
  let j : I := ⟨i,x,hx'⟩
  obtain ⟨t,hb',ht⟩ := hγ j x hx'
  exact mem_iUnion₂.mpr ⟨γ j,mem_range_self j,t,abs_le.mp
    (hb'.trans ((hM x hx.1).trans (le_max_left _ _))),ht⟩

#print axioms jump_arc_cover

end NonLocalLib.Kernel.Slicing
