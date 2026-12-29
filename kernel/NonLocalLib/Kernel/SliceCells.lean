module
public import NonLocalLib.Kernel.SliceBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exterior flux for a finite collection of cells
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}

variable {ι : Type*} [Fintype ι] {C : ι → Set E}

theorem whole_zero (he : ‖e‖ = 1) {f g : E → ℝ} (hd : along e f g)
    (hf : Tendsto f (cocompact E) (𝓝 0)) (hi : Integrable g volume) :
    (∫ x, g x) = 0 := by
  rw [split_integral he hi]
  apply integral_eq_zero_of_ae
  filter_upwards [(split_integrable he hi).prod_left_ae] with z hz
  have ht := hf.comp (isometry_point he z).isClosedEmbedding.tendsto_cocompact
  exact (integral_of_hasDerivAt_of_tendsto (hd z) hz
    (ht.mono_left atBot_le_cocompact) (ht.mono_left atTop_le_cocompact)).trans (sub_zero _)

theorem components_sum {g : E → ℝ} (hi : Integrable g volume)
    (hm : ∀ i, MeasurableSet (C i))
    (hs : ∀ᵐ x ∂volume, ∀ i j, x ∈ C i → x ∈ C j → i = j) :
    (∫ x in ⋃ i, C i, g x) = ∑ i, ∫ x in C i, g x := by
  classical
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_finsetSum _ (fun i _ => hi.indicator (hm i)),
    ← integral_indicator (MeasurableSet.iUnion hm)]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  by_cases h : x ∈ ⋃ i, C i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rw [indicator_of_mem h,Finset.sum_eq_single i,indicator_of_mem hi]
    · intro j _ hj
      exact indicator_of_notMem (fun h' => hj (hx j i h' hi)) _
    · simp
  rw [indicator_of_notMem h]
  exact (Finset.sum_eq_zero fun i _ =>
    indicator_of_notMem (fun hi => h (mem_iUnion.mpr ⟨i,hi⟩)) _).symm

theorem exterior_component (he : ‖e‖ = 1) {f g : E → ℝ} (hd : along e f g)
    (hf : Tendsto f (cocompact E) (𝓝 0)) (hi : Integrable g volume)
    (hk : ∀ i, IsCompact (C i)) (hc : ∀ i, Convex ℝ (C i))
    (hs : ∀ᵐ x ∂volume, ∀ i j, x ∈ C i → x ∈ C j → i = j) :
    (∫ x in (⋃ i, C i)ᶜ, g x) = ∑ i, component (C i) e f := by
  have hm := fun i => (hk i).measurableSet
  have h := integral_add_compl (MeasurableSet.iUnion hm) hi
  rw [components_sum hi hm hs,whole_zero he hd hf hi] at h
  have hp (i : ι) := projected_flux he (hk i) (hc i) hd (hi.integrableOn)
  simp_rw [hp,Finset.sum_neg_distrib] at h
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg,add_comm] using h)

#print axioms whole_zero
#print axioms components_sum
#print axioms exterior_component

end NonLocalLib.Kernel.Slicing
