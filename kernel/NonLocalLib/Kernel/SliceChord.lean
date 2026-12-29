module
public import NonLocalLib.Kernel.SliceFrame
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oriented chord endpoints of a compact convex cell
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} {K : Set E}

def chord (K : Set E) (e : E) (z : Screen e) := point e z ⁻¹' K

theorem isometry_point (he : ‖e‖ = 1) (z : Screen e) : Isometry (point e z) := by
  refine Isometry.of_dist_eq fun t u => ?_
  rw [point,point,dist_add_left,dist_eq_norm,← sub_smul,norm_smul,he,mul_one,dist_eq_norm]

theorem compact_chord (he : ‖e‖ = 1) (hk : IsCompact K) (z : Screen e) :
    IsCompact (chord K e z) :=
  (isometry_point he z).isClosedEmbedding.isCompact_preimage hk

theorem convex_chord (hc : Convex ℝ K) (z : Screen e) :
    Convex ℝ (chord K e z) := by
  intro a ha b hb s t hs ht h
  have hx := hc (show point e z a ∈ K from ha) (show point e z b ∈ K from hb) hs ht h
  change _ + (s • a + t • b) • e ∈ K
  simp only [point,smul_add,← mul_smul] at hx
  rw [add_add_add_comm,← add_smul,h,one_smul,← add_smul] at hx
  exact hx

theorem whole_chord (he : ‖e‖ = 1) (hk : IsCompact K) (hc : Convex ℝ K) (z : Screen e)
    (hn : (chord K e z).Nonempty) :
    chord K e z = Icc (sInf (chord K e z)) (sSup (chord K e z)) := by
  have hp := compact_chord he hk z
  refine Subset.antisymm (fun _ ht => ⟨csInf_le hp.bddBelow ht,le_csSup hp.bddAbove ht⟩) ?_
  exact (convex_chord hc z).ordConnected.out (hp.sInf_mem hn) (hp.sSup_mem hn)

theorem endpoints (he : ‖e‖ = 1) (hk : IsCompact K) (z : Screen e)
    (hn : (chord K e z).Nonempty) :
    point e z (sInf (chord K e z)) ∈ frontier K ∧
    point e z (sSup (chord K e z)) ∈ frontier K := by
  let a := sInf (chord K e z)
  let b := sSup (chord K e z)
  have hp := compact_chord he hk z
  have h (t : ℝ) (ht : point e z t ∈ interior K) :
      ∃ r > (0:ℝ), ball t r ⊆ chord K e z :=
    Metric.mem_nhds_iff.mp ((isometry_point he z).continuous.continuousAt (mem_interior_iff_mem_nhds.mp ht))
  constructor
  · refine ⟨subset_closure (hp.sInf_mem hn),fun hi => ?_⟩
    obtain ⟨r,hr,hsub⟩ := h a hi
    have hm : a-r/2 ∈ ball a r := by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith
    have ht : a ≤ a-r/2 := csInf_le hp.bddBelow (hsub hm)
    linarith
  · refine ⟨subset_closure (hp.sSup_mem hn),fun hi => ?_⟩
    obtain ⟨r,hr,hsub⟩ := h b hi
    have hm : b+r/2 ∈ ball b r := by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith
    have ht : b+r/2 ≤ b := le_csSup hp.bddAbove (hsub hm)
    linarith

#print axioms isometry_point
#print axioms compact_chord
#print axioms convex_chord
#print axioms whole_chord
#print axioms endpoints

end NonLocalLib.Kernel.Slicing
