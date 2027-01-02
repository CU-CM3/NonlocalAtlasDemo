module

public import NonLocalLib.Kernel.CornerGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coverage and separation on the outer grid

The cell containing a point is located using the floors of its coordinates.
On the hypotenuse a grid vertex may have to use the preceding square.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner.Grid

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {m : ℕ} {p : Plane}

theorem cover (hp : p ∈ tile .tip m) (hs : 1 < p 0 + p 1) :
    ∃ q : Index m, p ∈ simplex q := by
  let i := ⌊p 0⌋₊
  let j := ⌊p 1⌋₊
  have a : (i:ℝ) ≤ p 0 := Nat.floor_le hp.1
  have b : (j:ℝ) ≤ p 1 := Nat.floor_le hp.2.1
  have c : p 0 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have d : p 1 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have e : p 0+p 1 ≤ m := hp.2.2
  by_cases he : p 0+p 1 ≤ (i:ℝ)+j+1
  · have hg : 0 < (i:ℝ)+j := by linarith
    have hg' : 0 < i+j := by exact_mod_cast hg
    by_cases hk : i+j+1 ≤ m
    · refine ⟨⟨i,j,false,by simp; omega⟩,?_⟩
      rw [member]
      exact ⟨a,b,he⟩
    have hm : (i:ℝ)+j ≤ m := by linarith
    have hm' : i+j ≤ m := by exact_mod_cast hm
    have hs' : (1:ℝ) < m := hs.trans_le e
    have hs'' : 1 < m := by exact_mod_cast hs'
    obtain ⟨u,v,hu,hv,h⟩ : ∃ u v : ℕ, u ≤ i ∧ v ≤ j ∧ u+v+1=m := by
      by_cases hi : i = 0
      · exact ⟨0,j-1,by omega,by omega,by omega⟩
      exact ⟨i-1,j,by omega,by omega,by omega⟩
    refine ⟨⟨u,v,false,by simp; omega⟩,?_⟩
    rw [member]
    have hv' : (u:ℝ)+v+1 = m := by exact_mod_cast h
    exact ⟨le_trans (by exact_mod_cast hu) a,le_trans (by exact_mod_cast hv) b,e.trans_eq hv'.symm⟩
  have hk : (i:ℝ)+j+1 < m := by linarith
  have hk' : i+j+1 < m := by exact_mod_cast hk
  refine ⟨⟨i,j,true,by simp; omega⟩,?_⟩
  rw [member]
  exact ⟨c.le,d.le,(lt_of_not_ge he).le⟩

theorem step_inside {S : Set Plane} (hp : p ∈ interior S) :
    ∃ z ∈ S, p 0 < z 0 ∧ p 1 < z 1 := by
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let z := pt (p 0 + δ/4) (p 1 + δ/4)
  have he : z ∈ ball p δ := by
    apply mem_ball.mpr
    apply (dist_add z p).trans_lt
    simp only [z,pt_x,pt_y,add_sub_cancel_left,abs_of_nonneg (show 0 ≤ δ/4 by positivity)]
    linarith
  exact ⟨z,interior_subset (h he),by simp [z,hδ],by simp [z,hδ]⟩

theorem aligned {q l : Index m} (hp : p ∈ interior (simplex q))
    (hp' : p ∈ interior (simplex l)) : l.i ≤ q.i ∧ l.j ≤ q.j := by
  obtain ⟨z,hz,hx,hy⟩ := step_inside hp
  obtain ⟨a,_,b,_⟩ := square (interior_subset hp')
  obtain ⟨_,c,_,d⟩ := square hz
  have hi : (l.i:ℝ) < q.i+1 := by linarith
  have hj : (l.j:ℝ) < q.j+1 := by linarith
  have h : l.i < q.i+1 := by exact_mod_cast hi
  have e : l.j < q.j+1 := by exact_mod_cast hj
  omega

theorem upper_interior {q : Index m} (hp : p ∈ interior (simplex q))
    (hq : q.flipped = false) : p 0+p 1 < (q.i:ℝ)+q.j+1 := by
  obtain ⟨z,hz,hx,hy⟩ := step_inside hp
  rw [member,ite_eq_right (by simp [hq])] at hz
  linarith [hz.2.2]

theorem disjoint {q l : Index m} (h : q ≠ l) :
    Disjoint (interior (simplex q)) (interior (simplex l)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨a,b⟩ := aligned hp hq
  obtain ⟨c,d⟩ := aligned hq hp
  have hi := le_antisymm c a
  have hj := le_antisymm d b
  have ne : q.flipped ≠ l.flipped := by
    intro e
    apply h
    apply Index.code_inj
    simp [Index.code,hi,hj,e]
  cases h₁ : q.flipped <;> cases h₂ : l.flipped
  · exact ne (h₁.trans h₂.symm)
  · have he := upper_interior hp h₁
    have hm := interior_subset hq
    rw [member,ite_eq_left h₂] at hm
    rw [hi,hj] at he
    exact he.not_ge hm.2.2
  · have he := upper_interior hq h₂
    have hm := interior_subset hp
    rw [member,ite_eq_left h₁] at hm
    rw [hi,hj] at hm
    exact he.not_ge hm.2.2
  exact ne (h₁.trans h₂.symm)

#print axioms cover
#print axioms disjoint

end NonLocalLib.Kernel.Corner.Grid
