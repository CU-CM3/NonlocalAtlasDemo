module
public import NonLocalLib.Kernel.SectionLift
public import NonLocalLib.Kernel.SpecialAtom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Only the actual essential jumps contribute on a volume-null set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit (Test)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {D : Set E} {v φ : E → ℝ}
open NonLocalLib.Kernel.SliceLimit (jumps)
variable {J A : Set E}

theorem null_chords (he : ‖e‖ = 1) (ha : volume A = 0) :
    ∀ᵐ z : Screen e ∂volume, ∀ᵐ t : ℝ ∂volume, point e z t ∉ A := by
  have ht : ∀ᵐ x ∂(volume : Measure E), x ∉ A := ae_iff.mpr (by simpa using ha)
  have hg := ((frame_volume he).comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae ht
  simpa only [Function.comp_apply,Prod.swap_prod_mk,frame_apply] using Measure.ae_ae_of_ae_prod hg

theorem SectionField.singular (h : SectionField D v e) (he : ‖e‖ = 1)
    (ha : volume A = 0) :
    ∀ᵐ z : Screen e ∂volume, h.reading z (window D A) =
      ∫ t, atomValue (h.sites z) (h.atoms z) t * window D A (point e z t) ∂Measure.count := by
  filter_upwards [null_chords he ha,h.law] with z hz hl
  have hv : (∫ t, h.density z t * window D A (point e z t)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with t ht
    rw [window,indicator_of_notMem (show point e z t ∉ D ∩ A from fun hh => ht hh.2),mul_zero,Pi.zero_apply]
  rw [SectionField.reading,hv,zero_add,← integral_indicator hl.1.countable.measurableSet]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ h.sites z <;> simp [atomValue,ht]

/-- All one-dimensional jumps on almost every line land in J. This is
a geometric inclusion, with no density or tangent assumptions. -/
def LandsIn (D : Set E) (v : E → ℝ) (e : E) (J : Set E) : Prop :=
  ∀ᵐ z : Screen e ∂volume, jumps (chord D e z) (v ∘ point e z) ⊆ chord J e z

theorem SectionField.no_residual (h : SectionField D v e) (he : ‖e‖ = 1)
    (ha : volume A = 0) (hj : LandsIn D v e J) (hd : Disjoint A J) :
    ∀ᵐ z : Screen e ∂volume, h.reading z (window D A) = 0 := by
  filter_upwards [h.singular he ha,h.law,hj] with z hz hl ht
  rw [hz]
  apply integral_eq_zero_of_ae
  filter_upwards with t
  by_cases hh : atomValue (h.sites z) (h.atoms z) t = 0
  · rw [hh,zero_mul,Pi.zero_apply]
  have hi : point e z t ∈ J := ht (hl.1.atom_iff.mpr hh)
  rw [window,indicator_of_notMem
    (show point e z t ∉ D ∩ A from fun he' => Set.disjoint_left.mp hd he'.2 hi),mul_zero,Pi.zero_apply]

#print axioms null_chords
#print axioms SectionField.singular
#print axioms SectionField.no_residual

end NonLocalLib.Kernel.Slicing
