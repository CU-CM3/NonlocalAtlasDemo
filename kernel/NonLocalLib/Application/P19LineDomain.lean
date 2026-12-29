module
public import NonLocalLib.Kernel.Equator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The domain and variables of equations (6.114) and (6.130)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {k : ℕ} {D B J : Set E} {b : E → E}

abbrev Families (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  (e : Directions E) → Screen e.val → Set ℝ

/-- Count the slice jumps lying in B, integrated only over lines through D. -/
def along (D B : Set E) (S : Families E) (e : Directions E) : ℝ≥0∞ :=
  ∫⁻ z in intersects D e.val, Measure.count (S e z ∩ chord B e.val z)

/-- The averaging convention in (6.129), allowing infinite total area. -/
def jumpMeasure (k : ℕ) (D B : Set E) (S : Families E) : ℝ≥0∞ :=
  (normalFactor k)⁻¹ * ∫⁻ e, along D B S e ∂directionMeasure k E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem open_projection (hD : IsOpen D) (e : E) : IsOpen (intersects D e) := by
  have hh : intersects D e = ⋃ t : ℝ, (fun z : Screen e => point e z t) ⁻¹' D := by
    ext z
    rw [mem_iUnion]
    rfl
  rw [hh]
  exact isOpen_iUnion fun t => hD.preimage
    (show Continuous (fun z : Screen e => z.val + t • e) by fun_prop)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem count_mask (hJ : J ⊆ D) {z : Screen e} {s : Set ℝ}
    (hs : z ∈ intersects D e → s = chord J e z) (B : Set E) :
    (intersects D e).indicator (fun _ => Measure.count (s ∩ chord B e z)) z =
      encounters e (B ∩ J) z := by
  by_cases hz : z ∈ intersects D e
  · rw [indicator_of_mem hz,hs hz,encounters,chord,chord,chord,preimage_inter,inter_comm]
  have he : chord (B ∩ J) e z = ∅ :=
    eq_empty_of_forall_notMem fun t ht => hz ⟨t,hJ ht.2⟩
  rw [indicator_of_notMem hz,encounters,he,measure_empty]

theorem along_eq (hD : IsOpen D) (hJ : J ⊆ D) {S : Families E} {v : Directions E}
    (hs : ∀ᵐ z : Screen v.val ∂volume, z ∈ intersects D v.val → S v z = chord J v.val z)
    (B : Set E) : along D B S v = counts (B ∩ J) v := by
  rw [along,← lintegral_indicator (open_projection hD _).measurableSet]
  apply lintegral_congr_ae
  filter_upwards [hs] with z hz
  by_cases ha : z ∈ intersects D v.val
  · rw [indicator_of_mem ha]
    exact (indicator_of_mem ha _).symm.trans (count_mask hJ hz B)
  rw [indicator_of_notMem ha]
  exact (indicator_of_notMem ha _).symm.trans (count_mask hJ hz B)

#print axioms open_projection
#print axioms count_mask
#print axioms along_eq

end NonLocalLib.Application.P19.IntegralGeometry
