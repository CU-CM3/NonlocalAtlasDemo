module

public import NonLocalLib.Kernel.CornerLabels
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The union of the uniform grid and the corner mesh

Cells use one set of vertex labels on both sides of the joining line.
Interior separation and all size comparisons are direct geometric facts.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner.Grid

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {m n : ℕ} {p : Plane}

def part : Piece m n → Set Plane
  | .inl c => region c
  | .inr q => simplex q

def unitSize : Piece m n → ℝ
  | .inl c => radius c
  | .inr _ => 1

def base : Piece m n → Plane
  | .inl c => center (kind c) (radius c)
  | .inr q => place q (center .tip 1)

def labels : Piece m n → Finset (Label m n)
  | .inl c => (vertices c).image Sum.inl
  | .inr q => Finset.univ.filter (fun v => activeGrid v ∧ point v ∈ simplex q)

theorem c_mem {v : Node n} {c : Cell n} :
    (Sum.inl v : Label m n) ∈ labels (.inl c) ↔ v ∈ vertices c := by
  simp [labels]

theorem q_mem {v : Label m n} {q : Index m} :
    v ∈ labels (.inr q) ↔ activeGrid v ∧ point v ∈ simplex q := by
  simp [labels]

theorem labels_card (c : Piece m n) : (labels c).card ≤ 3 := by
  rcases c with c|q
  · exact Finset.card_image_le.trans (three c).le
  let f : Label m n → Plane := fun v => chart q (point v)
  have hf : Function.Injective f := by
    intro x y h
    apply point_inj m n
    simpa [f] using congrArg (place q) h
  suffices h : (labels (Sum.inr q : Piece m n)).image f ⊆ standard by
    have he := (Finset.card_le_card h).trans standard_card
    rwa [Finset.card_image_of_injective _ hf] at he
  intro p hp
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  exact lattice_vertex (grid_label (q_mem.mp hv).1) (q_mem.mp hv).2

theorem attached (v : Label m n) : ∃ c, v ∈ labels c := by
  rcases v with v|e
  · obtain ⟨c,h⟩ := incident v
    exact ⟨.inl c,c_mem.mpr h⟩
  obtain ⟨q,h⟩ := cover (extra_in e) (lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (extra_large e))
  exact ⟨.inr q,q_mem.mpr ⟨trivial,h⟩⟩

theorem point_mem {v : Label m n} {c : Piece m n} (h : v ∈ labels c) : point v ∈ part c := by
  rcases c with c|q
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact vertex_mem hi
  exact (q_mem.mp h).2

theorem part_compact (c : Piece m n) : IsCompact (part c) := by
  rcases c with c|q
  · exact tile_compact _ (radius_pos _)
  exact simplex_compact _

theorem part_convex (c : Piece m n) : Convex ℝ (part c) := by
  rcases c with c|q
  · exact tile_convex _ _
  exact simplex_convex _

theorem unit_bounds (c : Piece m n) : scale n ≤ unitSize c ∧ unitSize c ≤ 1 := by
  rcases c with c|q
  · exact radius_between _
  exact ⟨(scale_anti (Nat.zero_le n)).trans_eq scale_zero,le_rfl⟩

theorem part_inball (c : Piece m n) :
    closedBall (base c) (2*unitSize c/64) ⊆ part c := by
  rcases c with c|q
  · exact tile_inball _ (radius_pos _)
  simpa only [base,unitSize,mul_one,part] using simplex_inball q

theorem part_diam {c : Piece m n} {z : Plane} (hp : p ∈ part c) (hz : z ∈ part c) :
    dist p z ≤ 2*unitSize c := by
  rcases c with c|q
  · exact tile_diameter hp hz
  simpa only [unitSize,mul_one] using simplex_diam (q:=q) hp hz

theorem joint_level {c : Cell n} {q : Index m} {v : Label m n}
    (hi : v ∈ labels (.inl c)) (hj : v ∈ labels (.inr q)) : radius c = 1 := by
  have hg := grid_level (q_mem.mp hj).1
  have hp : point v ∈ region c := point_mem hi
  exact le_antisymm (radius_between c).2 (hg.trans (inside_tip hp).2.2)

theorem adjacent {v : Label m n} {c l : Piece m n}
    (h : v ∈ labels c) (e : v ∈ labels l) : unitSize c ≤ 2*unitSize l := by
  rcases c with c|q <;> rcases l with l|j
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact shared_bound hi (c_mem.mp e)
  · norm_num [unitSize,joint_level h e]
  · norm_num [unitSize,joint_level e h]
  norm_num [unitSize]

theorem part_range (hm : 1 ≤ m) {c : Piece m n} (hp : p ∈ part c) : p ∈ tile .tip m := by
  rcases c with c|q
  · obtain ⟨a,b,h⟩ := inside_unit (c:=c) hp
    exact ⟨a,b,h.trans (by exact_mod_cast hm)⟩
  exact (strip (q:=q) hp).2

theorem union_parts (hm : 1 ≤ m) (n : ℕ) : (⋃ c : Piece m n, part c) = tile .tip m := by
  refine Subset.antisymm (iUnion_subset fun c _ hp => part_range hm (c:=c) hp) ?_
  intro p hp
  rcases le_or_gt (p 0+p 1) 1 with h|h
  · have he : p ∈ tile .tip 1 := ⟨hp.1,hp.2.1,h⟩
    rw [← union_eq n,mem_iUnion] at he
    obtain ⟨c,hc⟩ := he
    exact mem_iUnion.mpr ⟨.inl c,hc⟩
  obtain ⟨q,hq⟩ := cover hp h
  exact mem_iUnion.mpr ⟨.inr q,hq⟩

theorem joint_disjoint (c : Cell n) (q : Index m) :
    Disjoint (interior (region c)) (interior (simplex q)) := by
  apply interior_separation (c:=1) (r:=1) zero_lt_one
  · intro p hp
    rw [one_mul]
    exact (inside_unit hp).2.2
  intro p hp
  rw [one_mul]
  exact (strip hp).1

theorem parts_disjoint {c l : Piece m n} (h : c ≠ l) :
    Disjoint (interior (part c)) (interior (part l)) := by
  rcases c with c|q <;> rcases l with l|j
  · exact regions_disjoint fun e => h (congrArg _ e)
  · exact joint_disjoint _ _
  · exact (joint_disjoint _ _).symm
  exact disjoint fun e => h (congrArg _ e)

#print axioms labels_card
#print axioms union_parts
#print axioms adjacent
#print axioms parts_disjoint

end NonLocalLib.Kernel.Corner.Grid
