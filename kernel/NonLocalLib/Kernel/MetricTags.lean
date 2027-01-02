module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite tagged decompositions on a bounded horizon

The pieces are measurable and disjoint. Empty pieces have zero weight.
Every nonempty piece contains its tag. A finite ball cover of a compact
set gives arbitrarily fine partitions of each measurable subset.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.TaggedIntegral

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {s K : Set X}

structure Partition (s : Set X) where
  n : ℕ
  cell : Fin n → Set X
  tag : Fin n → X
  meas : ∀ i, MeasurableSet (cell i)
  disjoint : Pairwise (Function.onFun Disjoint cell)
  covers : (⋃ i, cell i) = s
  member : ∀ i, (cell i).Nonempty → tag i ∈ cell i

def Partition.fine (P : Partition s) (r : ℝ) :=
  ∀ i, ∀ x ∈ P.cell i, dist (P.tag i) x < r

omit [MetricSpace X] in
theorem Partition.subset (P : Partition s) (i) : P.cell i ⊆ s :=
  (subset_iUnion P.cell i).trans_eq P.covers

theorem exists_partition [Nonempty X] [OpensMeasurableSpace X] (hk : IsCompact K)
    (hs : MeasurableSet s) (he : s ⊆ K) {r : ℝ} (hr : 0 < r) :
    ∃ P : Partition s, P.fine r := by
  obtain ⟨T,_,ht,hc⟩ := hk.finite_cover_balls (half_pos hr)
  let _ : Fintype T := ht.fintype
  let e := Fintype.equivFin T
  let B := fun i => s ∩ ball (e.symm i).val (r/2)
  have hm (i) : MeasurableSet (B i) := hs.inter measurableSet_ball
  have hu : (⋃ i, disjointed B i) = s := by
    rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) fun x hx => ?_
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hc (he hx))
    refine mem_iUnion.mpr ⟨e ⟨y,hy⟩,hx,?_⟩
    rwa [e.symm_apply_apply]
  have hd (i) : MeasurableSet (disjointed B i) := by
    rw [disjointed_eq_inter_compl]
    exact (hm i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hm j).compl)
  have chooseTag (i) : ∃ x : X, (disjointed B i).Nonempty → x ∈ disjointed B i := by
    by_cases h : (disjointed B i).Nonempty
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨Classical.arbitrary X,fun h' => False.elim (h h')⟩
  choose t ht using chooseTag
  refine ⟨⟨_,disjointed B,t,hd,disjoint_disjointed B,hu,ht⟩,?_⟩
  intro i x hx
  have h₁ := mem_ball.mp (disjointed_subset B i (ht i ⟨x,hx⟩)).2
  have h₂ := mem_ball.mp (disjointed_subset B i hx).2
  change dist (t i) x < r
  exact (dist_triangle_right _ _ (e.symm i).val).trans_lt (by linarith)

#print axioms exists_partition

end NonLocalLib.Kernel.TaggedIntegral
