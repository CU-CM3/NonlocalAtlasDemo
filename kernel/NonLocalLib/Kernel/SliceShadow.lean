module
public import NonLocalLib.Kernel.SliceChord
public import Mathlib.Analysis.Convex.Measure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost every nonempty chord has positive length
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {K : Set E}

def screenMap (e : E) := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem screen_point (e : E) (z : Screen e) (t : ℝ) : screenMap e (point e z t) = z := by
  have ht : t • e ∈ (ℝ ∙ e)ᗮᗮ :=
    Submodule.le_orthogonal_orthogonal _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  rw [screenMap,point,map_add,Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal ht,
    add_zero,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem interior_line (he : ‖e‖ = 1) (hc : Convex ℝ K) (hne : (interior K).Nonempty) :
    ∀ᵐ z : Screen e ∂volume, (chord K e z).Nonempty → ∃ t, point e z t ∈ interior K := by
  let W := screenMap e '' interior K
  have hconv : Convex ℝ W := hc.interior.linear_image (screenMap e).toLinearMap
  have ha : ∀ᵐ z : Screen e ∂volume, z ∉ frontier W := by
    rw [ae_iff]; simpa only [not_not,ofPred_mem_eq] using hconv.addHaar_frontier volume
  filter_upwards [ha] with z hz
  rintro ⟨t,ht⟩
  have hm : z ∈ closure W := by
    apply image_closure_subset_closure_image (screenMap e).continuous
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hne]
    exact ⟨_,subset_closure (show point e z t ∈ K from ht),screen_point ..⟩
  have hw : z ∈ W := interior_subset (show z ∈ interior W from
    Classical.byContradiction fun hn => hz ⟨hm,hn⟩)
  obtain ⟨x,hx,hz'⟩ := hw
  obtain ⟨⟨r,y⟩,rfl⟩ := (frame he).surjective x
  rw [frame_apply,screen_point] at hz'
  rw [frame_apply,hz'] at hx
  exact ⟨r,hx⟩

theorem positive_chord (he : ‖e‖ = 1) (hk : IsCompact K) (hc : Convex ℝ K)
    (hne : (interior K).Nonempty) :
    ∀ᵐ z : Screen e ∂volume, (chord K e z).Nonempty →
      sInf (chord K e z) < sSup (chord K e z) := by
  filter_upwards [interior_line he hc hne] with z hz
  intro hn
  obtain ⟨t,ht⟩ := hz hn
  have hp := compact_chord he hk z
  have hm : t ∈ chord K e z := (show point e z t ∈ K from interior_subset ht)
  refine lt_of_lt_of_le ((csInf_le hp.bddBelow hm).lt_of_ne ?_) (le_csSup hp.bddAbove hm)
  intro heq
  exact (endpoints he hk z hn).1.2 (heq.symm ▸ ht)

#print axioms screen_point
#print axioms interior_line
#print axioms positive_chord

end NonLocalLib.Kernel.Slicing
