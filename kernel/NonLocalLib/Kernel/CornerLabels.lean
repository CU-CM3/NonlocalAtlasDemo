module

public import NonLocalLib.Kernel.CornerTentSimplex
public import NonLocalLib.Kernel.CornerPairing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Nodes of the combined mesh

Only coordinates with sum at least two receive new labels. The outer
grid reuses the two endpoints of the common edge x+y=1.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner.Grid

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

structure Extra (m : ℕ) where
  i : ℕ
  j : ℕ
  lo : 2 ≤ i+j
  hi : i+j ≤ m

variable {m n : ℕ}

def Extra.code (v : Extra m) : Fin (m+1) × Fin (m+1) :=
  (⟨v.i,by have := v.hi; omega⟩,⟨v.j,by have := v.hi; omega⟩)

theorem Extra.code_inj : Function.Injective (Extra.code (m:=m)) := by
  rintro ⟨i,j,a,b⟩ ⟨k,l,c,d⟩ h
  simp [Extra.code] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

noncomputable instance (m : ℕ) : Fintype (Extra m) := Fintype.ofInjective _ Extra.code_inj

abbrev Label (m n : ℕ) := Node n ⊕ Extra m
abbrev Piece (m n : ℕ) := Cell n ⊕ Index m

def point : Label m n → Plane
  | .inl i => location i
  | .inr v => pt v.i v.j

def activeGrid : Label m n → Prop
  | .inl i => i = leftNode 0 ∨ i = rightNode 0
  | .inr _ => True

theorem node_unit (v : Node n) : location v ∈ tile .tip 1 := by
  obtain ⟨c,h⟩ := incident v
  exact inside_unit (vertex_mem h)

theorem extra_large (v : Extra m) : 2 ≤ (v.i:ℝ) + v.j := by exact_mod_cast v.lo

theorem extra_in (v : Extra m) : pt v.i v.j ∈ tile .tip m :=
  ⟨by simp,by simp,by simp only [pt_x,pt_y]; exact_mod_cast v.hi⟩

theorem edge_nodes {v : Node n} (h : 1 ≤ location v 0+location v 1) :
    v = leftNode 0 ∨ v = rightNode 0 := by
  rcases v with _|⟨i,b⟩
  · norm_num [location] at h
  have he : scale i.val = scale 0 := by
    rw [scale_zero]
    apply le_antisymm ((scale_anti (Nat.zero_le _)).trans_eq scale_zero)
    cases b <;> simpa [location] using h
  have hf : i = 0 := Fin.ext (scale_injective he)
  subst i
  cases b
  · exact Or.inl rfl
  exact Or.inr rfl

theorem grid_label {v : Label m n} (h : activeGrid v) : gridPoint (point v) := by
  rcases v with i|e
  · change i = leftNode 0 ∨ i = rightNode 0 at h
    rcases h with rfl|rfl
    · exact ⟨1,0,by simp [point,leftNode,location]⟩
    exact ⟨0,1,by simp [point,rightNode,location]⟩
  exact ⟨e.i,e.j,by simp [point]⟩

theorem grid_level {v : Label m n} (h : activeGrid v) : 1 ≤ point v 0+point v 1 := by
  rcases v with i|e
  · change i = leftNode 0 ∨ i = rightNode 0 at h
    rcases h with rfl|rfl <;> simp [point,leftNode,rightNode,location]
  exact le_trans (by norm_num : (1:ℝ) ≤ 2) (extra_large e)

theorem point_inj (m n : ℕ) : Function.Injective (point (m:=m) (n:=n)) := by
  have neq (v : Node n) (e : Extra m) : location v ≠ pt e.i e.j := by
    intro h
    have he : location v 0+location v 1 ≤ 1 := (node_unit v).2.2
    rw [h,pt_x,pt_y] at he
    linarith [extra_large e]
  rintro (v|e) (w|f) h
  · exact congrArg Sum.inl (location_injective n h)
  · exact False.elim (neq _ _ h)
  · exact False.elim (neq _ _ h.symm)
  have hx := congrArg (fun p : Plane => p 0) h
  have hy := congrArg (fun p : Plane => p 1) h
  apply congrArg Sum.inr
  apply Extra.code_inj
  simp [point] at hx hy
  simp [Extra.code,hx,hy]

theorem count_bound (m n : ℕ) : 2*n+3 ≤ Fintype.card (Label m n) := by
  rw [← node_count n]
  exact Fintype.card_le_of_injective (fun i : Node n => (Sum.inl i : Label m n))
    Sum.inl_injective

#print axioms point_inj
#print axioms count_bound

end NonLocalLib.Kernel.Corner.Grid
