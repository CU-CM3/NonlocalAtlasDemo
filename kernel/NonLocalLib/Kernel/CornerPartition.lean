module

public import NonLocalLib.Kernel.CornerTrial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The nodal functions reproduce constants throughout the triangle

On the corner this is the sum of the three barycentric weights. On an
outer triangle the active labels are in bijection with the three vertices
of its reference simplex. The same formula holds on the interfaces.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner.Grid

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Finset

variable {m n : ℕ} {p : Plane}

theorem corner_sum (n : ℕ) (hp : p ∈ tile .tip 1) : ∑ i : Node n, basis i p = 1 := by
  rw [← union_eq n,mem_iUnion] at hp
  obtain ⟨c,hc⟩ := hp
  simp only [basis,on_cell _ hc]
  rcases c with _ | ⟨i,b⟩
  · have hr := scale_pos n
    simp [localValue,← sum_div,sum_add_distrib]
    field_simp
    ring
  have hr := scale_pos i.val
  cases b <;> simp [localValue,← sum_div,sum_add_distrib] <;> field_simp <;> ring

theorem grid_place (q : Index m) (hp : gridPoint p) : gridPoint (place q p) := by
  obtain ⟨i,j,rfl⟩ := hp
  unfold place
  split
  · refine ⟨q.i+1-i,q.j+1-j,?_⟩
    ext k
    fin_cases k <;> simp
  refine ⟨i+q.i,j+q.j,?_⟩
  ext k
  fin_cases k <;> simp

theorem has_label (n : ℕ) {q : Index m} (hg : gridPoint p) (hp : p ∈ simplex q) :
    ∃ v : Label m n, activeGrid v ∧ point v = p := by
  obtain ⟨i,j,rfl⟩ := hg
  obtain ⟨hl,hx,hy,hh⟩ := strip hp
  simp only [pt_x,pt_y] at hl hx hy hh
  have hi : 0 ≤ i := by exact_mod_cast hx
  have hj : 0 ≤ j := by exact_mod_cast hy
  have he : 1 ≤ i + j := by exact_mod_cast hl
  have hf : i + j ≤ (m:ℤ) := by exact_mod_cast hh
  rcases (show i=1 ∧ j=0 ∨ i=0 ∧ j=1 ∨ 2 ≤ i.toNat + j.toNat by omega) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | h
  · exact ⟨.inl (leftNode 0),Or.inl rfl,by simp [point,leftNode,location]⟩
  · exact ⟨.inl (rightNode 0),Or.inr rfl,by simp [point,rightNode,location]⟩
  refine ⟨.inr ⟨i.toNat,j.toNat,h,by omega⟩,trivial,?_⟩
  change pt (i.toNat:ℝ) (j.toNat:ℝ) = pt i j
  rw [← Int.cast_natCast (R:=ℝ) i.toNat,← Int.cast_natCast (R:=ℝ) j.toNat,
    Int.toNat_of_nonneg hi,Int.toNat_of_nonneg hj]

theorem chart_labels (n : ℕ) (q : Index m) :
    (labels (.inr q : Piece m n)).image (fun v => chart q (point v)) = standard := by
  ext w
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact lattice_vertex (grid_label (q_mem.mp hv).1) (q_mem.mp hv).2
  intro hw
  have hg : gridPoint w := by
    rcases standard_mem.mp hw with rfl|rfl|rfl
    · exact ⟨0,0,by simp⟩
    · exact ⟨1,0,by simp⟩
    exact ⟨0,1,by simp⟩
  have hp : place q w ∈ simplex q := by
    rw [simplex,Set.mem_preimage,chart_place]
    exact standard_inside hw
  obtain ⟨v,hv,he⟩ := has_label n (grid_place q hg) hp
  exact ⟨v,q_mem.mpr ⟨hv,by rwa [he]⟩,by rw [he,chart_place]⟩

theorem standard_sum (hp : p ∈ tile .tip 1) : ∑ v ∈ standard, tent v p = 1 := by
  have h₁ : pt 0 0 ≠ pt 1 0 := fun h => by
    simpa using congrArg (fun p : Plane => p 0) h
  have h₂ : pt 0 0 ≠ pt 0 1 := fun h => by
    simpa using congrArg (fun p : Plane => p 1) h
  have h₃ : pt 1 0 ≠ pt 0 1 := fun h => by
    simpa using congrArg (fun p : Plane => p 0) h
  simp [standard,h₁,h₂,h₃,tent_origin hp,tent_east hp,tent_north hp]

theorem grid_sum (n : ℕ) {q : Index m} (hp : p ∈ simplex q) :
    ∑ v : Label m n, trial v p = 1 := by
  have he := standard_sum (p:=chart q p) hp
  rw [← chart_labels n q,sum_image] at he
  · rw [← sum_subset (Finset.subset_univ (labels (.inr q : Piece m n)))
      (fun _ _ hv => trial_off (c:=.inr q) hv hp)]
    refine Eq.trans (sum_congr rfl fun v hv => ?_) he
    rw [on_grid v hp,lattice,ite_eq_left (q_mem.mp hv).1,tent_chart]
  intro x _ y _ h
  apply point_inj m n
  simpa using congrArg (place q) h

theorem partition (n : ℕ) (hp : p ∈ tile .tip m) : ∑ v : Label m n, trial v p = 1 := by
  rcases le_or_gt (p 0+p 1) 1 with h|h
  · have he : p ∈ tile .tip 1 := ⟨hp.1,hp.2.1,h⟩
    simp only [Fintype.sum_sum_type,on_cap _ he,cap,corner_sum n he,sum_const_zero,add_zero]
  obtain ⟨q,hq⟩ := cover hp h
  exact grid_sum n hq

#print axioms corner_sum
#print axioms partition


end NonLocalLib.Kernel.Corner.Grid
