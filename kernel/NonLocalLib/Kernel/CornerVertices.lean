module

public import NonLocalLib.Kernel.CornerSubdivision
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Vertices, incidence, and local size comparison for corner meshes

Each axis has n+1 positive coordinates, plus the shared origin. Every
cell has three vertices. Incident cells are of comparable size.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {n : ℕ}

def leftNode (i : Fin (n+1)) : Node n := some (i,false)
def rightNode (i : Fin (n+1)) : Node n := some (i,true)

def location : Node n → Plane
  | none => pt 0 0
  | some (i,false) => pt (scale i.val) 0
  | some (i,true) => pt 0 (scale i.val)

def vertices : Cell n → Finset (Node n)
  | none => {none,leftNode (Fin.last n),rightNode (Fin.last n)}
  | some (i,false) => {leftNode i.castSucc,rightNode i.castSucc,leftNode i.succ}
  | some (i,true) => {leftNode i.succ,rightNode i.castSucc,rightNode i.succ}

theorem node_count (n : ℕ) : Fintype.card (Node n) = 2*n+3 := by
  simp only [Node,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

theorem cell_count (n : ℕ) : Fintype.card (Cell n) = 2*n+1 := by
  simp only [Cell,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

theorem three (c : Cell n) : (vertices c).card = 3 := by
  rcases c with _|⟨i,b⟩
  · simp [vertices,leftNode,rightNode]
  have he : i.castSucc ≠ i.succ := by
    intro h
    have e := congrArg Fin.val h
    simp at e
  cases b <;> simp [vertices,leftNode,rightNode,he,he.symm]

theorem incident (v : Node n) : ∃ c : Cell n, v ∈ vertices c := by
  rcases v with _ | ⟨i,b⟩
  · exact ⟨none,by simp [vertices]⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ⟨none,by cases b <;> simp [vertices,leftNode,rightNode]⟩
  exact ⟨some (j,false),by cases b <;> simp [vertices,leftNode,rightNode]⟩

theorem vertex_mem {c : Cell n} {v : Node n} (h : v ∈ vertices c) :
    location v ∈ region c := by
  rcases c with _ | ⟨i,b⟩
  · have hr := scale_pos n
    simp only [vertices,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [location,leftNode,rightNode,region,tile,kind,radius,depth,Fin.val_last,
        mem_ofPred_eq,pt_x,pt_y] <;> exact ⟨by linarith,by linarith,by linarith⟩
  have hr := scale_pos i.val
  cases b <;> simp only [vertices,Finset.mem_insert,Finset.mem_singleton] at h
  all_goals
    rcases h with rfl | rfl | rfl <;>
      simp only [location,leftNode,rightNode,region,tile,kind,radius,depth,Fin.val_castSucc,
        Fin.val_succ,scale_succ,mem_ofPred_eq,pt_x,pt_y] <;>
      exact ⟨by linarith,by linarith,by linarith⟩

def nodeScale : Node n → ℝ
  | none => scale n
  | some (i,_) => scale i.val

theorem share_scale {c : Cell n} {v : Node n} (h : v ∈ vertices c) :
    radius c / 2 ≤ nodeScale v ∧ nodeScale v ≤ radius c := by
  rcases c with _ | ⟨i,b⟩
  · have hr := scale_pos n
    simp only [vertices,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [radius,depth,nodeScale,leftNode,rightNode,Fin.val_last] <;>
      exact ⟨by linarith,le_rfl⟩
  have hr := scale_pos i.val
  cases b <;> simp only [vertices,Finset.mem_insert,Finset.mem_singleton] at h
  all_goals
    rcases h with rfl | rfl | rfl <;>
      simp only [radius,depth,nodeScale,leftNode,rightNode,Fin.val_castSucc,
        Fin.val_succ,scale_succ] <;> exact ⟨by linarith,by linarith⟩

theorem shared_bound {c l : Cell n} {v : Node n} (h : v ∈ vertices c) (e : v ∈ vertices l) :
    radius c ≤ 2 * radius l := by
  linarith only [(share_scale h).1,(share_scale e).2]

#print axioms node_count
#print axioms incident
#print axioms shared_bound

end NonLocalLib.Kernel.Corner
