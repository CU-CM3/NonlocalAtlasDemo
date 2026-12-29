module
public import NonLocalLib.Kernel.AreaShadow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting actual intersections of a line and a Borel patch
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

def encounters (e : E) (T : Set E) (z : Screen e) : ℝ≥0∞ :=
  Measure.count (chord T e z)

def total (e : E) (T : Set E) : ℝ≥0∞ := ∫⁻ z, encounters e T z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem empty_chord {z : Screen e} (h : z ∉ screenMap e '' T) :
    chord T e z = ∅ := by
  exact eq_empty_of_forall_notMem fun t ht => h ⟨point e z t,ht,screen_point e z t⟩

theorem counted_patch (he : ‖e‖ = 1) (hi : InjOn (screenMap e) T) :
    encounters e T = (screenMap e '' T).indicator (fun _ => 1) := by
  funext z
  by_cases hz : z ∈ screenMap e '' T
  · rw [indicator_of_mem hz]
    obtain ⟨x,hx,rfl⟩ := hz
    obtain ⟨⟨t,z⟩,rfl⟩ := (frame he).surjective x
    rw [frame_apply] at hx ⊢
    rw [screen_point]
    have hh : chord T e z = {t} := by
      ext s
      refine ⟨fun hs => (isometry_point he z).injective (hi hs hx ?_),?_⟩
      · rw [screen_point,screen_point]
      rintro rfl
      exact hx
    exact (congrArg (Measure.count (α:=ℝ)) hh).trans (Measure.count_singleton t)
  rw [indicator_of_notMem hz,encounters,empty_chord hz,measure_empty]

theorem patch_count (he : ‖e‖ = 1) (hm : MeasurableSet T) (hi : InjOn (screenMap e) T) :
    Measurable (encounters e T) ∧ total e T = volume (screenMap e '' T) := by
  have hb := hm.image_of_continuousOn_injOn (screenMap e).continuous.continuousOn hi
  rw [total,counted_patch he hi,lintegral_indicator hb,setLIntegral_const,one_mul]
  exact ⟨measurable_const.indicator hb,rfl⟩

variable {ι : Type*} [Countable ι] {C : ι → Set E}
omit [FiniteDimensional ℝ E] in
theorem encounters_union (he : ‖e‖ = 1) (hm : ∀ i, MeasurableSet (C i))
    (hp : Pairwise (Function.onFun Disjoint C)) :
    encounters e (⋃ i, C i) = fun z => ∑' i, encounters e (C i) z := by
  funext z
  simp only [encounters,chord,preimage_iUnion]
  refine measure_iUnion ?_ fun i => (hm i).preimage (isometry_point he z).continuous.measurable
  exact fun i j hij => (hp hij).preimage _

theorem total_union (he : ‖e‖ = 1) (hm : ∀ i, MeasurableSet (C i))
    (hp : Pairwise (Function.onFun Disjoint C)) (hc : ∀ i, Measurable (encounters e (C i))) :
    Measurable (encounters e (⋃ i, C i)) ∧ total e (⋃ i, C i) = ∑' i, total e (C i) := by
  simp only [total,encounters_union he hm hp]
  exact ⟨Measurable.tsum hc,lintegral_tsum fun i => (hc i).aemeasurable⟩

#print axioms empty_chord
#print axioms counted_patch
#print axioms patch_count
#print axioms encounters_union
#print axioms total_union

end NonLocalLib.Kernel.Slicing
