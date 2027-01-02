module

public import NonLocalLib.Kernel.CornerJoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P1 agreement on the interface between the grid and the refined corner

The only active nodes on the common edge are its two endpoints.
The respective restrictions are the two affine coordinates on that edge.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner.Grid

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {m n : ℕ} {p : Plane}

def cap : Label m n → Plane → ℝ
  | .inl i => basis i
  | .inr _ => fun _ => 0

def lattice (v : Label m n) (p : Plane) :=
  if activeGrid v then tent (point v) p else 0

def trial (v : Label m n) (p : Plane) :=
  if p ∈ tile .tip 1 then cap v p else if p ∈ tile .tip m then lattice v p else 0

theorem corner_edge (i : Node n) (hp : p ∈ tile .tip 1) (he : p 0+p 1 = 1) :
    basis i p = p 0 * (if i = leftNode 0 then 1 else 0) +
      p 1 * (if i = rightNode 0 then 1 else 0) := by
  let c := front (0 : Fin (n+1))
  have hr : radius c = 1 := by simp [c,radius,front_index]
  have hi : levelIndex c = 0 := Fin.ext (front_index _)
  have hc : p ∈ region c := by
    rw [region,hr]
    rcases (show kind c = .tip ∨ kind c = .outer from front_kind _) with h|h
    · rwa [h]
    rw [h]
    exact ⟨hp.2.1,by linarith [hp.1],hp.2.2⟩
  rw [basis,on_cell _ hc,edge_outer _ hc (he.trans hr.symm),hi,edgeValue,
    Fin.val_zero,scale_zero,div_one]

theorem across (v : Label m n) (hp : p ∈ tile .tip 1) (he : p 0+p 1 = 1) :
    cap v p = lattice v p := by
  rcases v with i|e
  · rw [cap,corner_edge i hp he,lattice,activeGrid]
    by_cases hi : i = leftNode 0
    · subst i
      simp [leftNode,rightNode,point,location,tent_east hp]
    by_cases hj : i = rightNode 0
    · subst i
      simp [leftNode,rightNode,point,location,tent_north hp]
    simp [hi,hj]
  rw [cap,lattice,ite_eq_left (show activeGrid (Sum.inr e : Label m n) from trivial)]
  exact (tent_interface (v:=point (Sum.inr e : Label m n)) (extra_large e) he).symm

theorem on_cap (v : Label m n) (hp : p ∈ tile .tip 1) : trial v p = cap v p := by
  rw [trial,ite_eq_left hp]

theorem on_grid (v : Label m n) {q : Index m} (hp : p ∈ simplex q) :
    trial v p = lattice v p := by
  rw [trial]
  split
  · next h => exact across v h (le_antisymm h.2.2 (strip hp).1)
  rw [ite_eq_left (strip hp).2]

theorem trial_out (hm : 1 ≤ m) (v : Label m n) (hp : p ∉ tile .tip m) : trial v p = 0 := by
  have h : p ∉ tile .tip 1 :=
    fun he => hp ⟨he.1,he.2.1,he.2.2.trans (by exact_mod_cast hm)⟩
  rw [trial,ite_eq_right h,ite_eq_right hp]

theorem trial_nodes (v w : Label m n) : trial v (point w) = if v=w then 1 else 0 := by
  rcases w with i|e
  · rw [on_cap v (p:=point (.inl i : Label m n)) (node_unit i)]
    rcases v with j|f
    · simp [cap,point,basis_vertex]
    simp [cap]
  have hw : activeGrid (Sum.inr e : Label m n) := trivial
  have hp : point (Sum.inr e : Label m n) ∉ tile .tip 1 := by
    intro h
    have h₁ : (e.i:ℝ)+e.j ≤ 1 := h.2.2
    linarith [extra_large e]
  rw [trial,ite_eq_right hp,ite_eq_left (show point (Sum.inr e : Label m n) ∈ tile .tip m from extra_in e),lattice]
  by_cases h : v = Sum.inr e
  · subst v
    simp [hw]
  rw [ite_eq_right h]
  split
  · next hv =>
      by_contra hh
      exact h (point_inj m n (tent_cardinal (grid_label hv) (grid_label hw) hh))
  rfl

theorem trial_range (v : Label m n) (p : Plane) : trial v p ∈ Icc (0:ℝ) 1 := by
  unfold trial lattice
  split
  · rcases v with i|e
    · exact basis_bounds _ _
    norm_num [cap]
  split
  · split
    · exact tent_range _ _
    norm_num
  norm_num

#print axioms across
#print axioms trial_nodes

end NonLocalLib.Kernel.Corner.Grid
