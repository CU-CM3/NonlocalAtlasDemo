module

public import NonLocalLib.Kernel.CornerSubdivision
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Pairing internal edges of the dyadic corner mesh

Edge 0 lies on an axis. Edge 1 faces the next smaller cell and edge
2 faces the previous larger cell. Exterior edges are fixed points.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {n : ℕ}

abbrev Side (n : ℕ) := Cell n × Fin 3

def front : Fin (n+1) → Cell n :=
  Fin.lastCases none (fun i => some (i,false))

@[simp] theorem front_last (n : ℕ) : front (Fin.last n) = none := by simp [front]

@[simp] theorem front_cast (i : Fin n) : front i.castSucc = some (i,false) := by simp [front]

def previous : Fin (n+1) → Side n :=
  Fin.cases (front 0,2) (fun i => (some (i,true),1))

@[simp] theorem prev_zero (n : ℕ) : previous (0 : Fin (n+1)) = (front 0,2) := by
  simp [previous]

@[simp] theorem prev_succ (i : Fin n) : previous i.succ = (some (i,true),1) := by
  simp [previous]

def partner : Side n → Side n
  | (c,0) => (c,0)
  | (none,1) => (none,1)
  | (none,2) => previous (Fin.last n)
  | (some (i,false),1) => (some (i,true),2)
  | (some (i,false),2) => previous i.castSucc
  | (some (i,true),1) => (front i.succ,2)
  | (some (i,true),2) => (some (i,false),1)

theorem partner_front (i : Fin (n+1)) : partner (front i,2) = previous i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [front_last]; rfl
  rw [front_cast]; rfl

theorem partner_previous (i : Fin (n+1)) : partner (previous i) = (front i,2) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [prev_zero,partner_front,prev_zero]
  rw [prev_succ]; rfl

theorem paired : Function.Involutive (partner (n:=n)) := by
  rintro ⟨c,k⟩
  fin_cases k
  · rfl
  · rcases c with _|⟨i,b⟩
    · rfl
    cases b
    · rfl
    exact (partner_front i.succ).trans (prev_succ i)
  rcases c with _|⟨i,b⟩
  · exact (partner_previous (Fin.last n)).trans (by rw [front_last]; rfl)
  cases b
  · exact (partner_previous i.castSucc).trans (by rw [front_cast]; rfl)
  rfl

theorem front_index (i : Fin (n+1)) : depth (front i) = i.val := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [front_last]; rfl
  rw [front_cast]; rfl

theorem front_kind (i : Fin (n+1)) :
    kind (front i) = .tip ∨ kind (front i) = .outer := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [front_last]; exact Or.inl rfl
  rw [front_cast]; exact Or.inr rfl

/-- Fixed faces are exactly the two axes and the hypotenuse,
with each axis possibly split into shorter segments. -/
theorem outer_side (a : Side n) : partner a = a ↔
    a.2 = 0 ∨ a = (none,1) ∨ a = (front 0,2) := by
  have key (i : Fin (n+1)) : previous i = (front i,2) ↔ (front i,2) = (front 0,2) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    rw [prev_succ]
    have h : front j.succ ≠ front 0 := by
      intro e
      have f := congrArg depth e
      simp [front_index] at f
    simp [h]
  rcases a with ⟨c,k⟩
  fin_cases k
  · simp [partner]
  · rcases c with _ | ⟨i,b⟩
    · simp [partner]
    cases b <;> simp [partner]
  rcases c with _ | ⟨i,b⟩
  · simpa [partner] using key (Fin.last n)
  cases b
  · simpa [partner] using key i.castSucc
  have h : (some (i,true) : Cell n) ≠ front 0 := by
    intro he
    have ht := front_kind (0 : Fin (n+1))
    rw [← he] at ht
    simp [kind] at ht
  simp [partner,h]

#print axioms paired
#print axioms outer_side

end NonLocalLib.Kernel.Corner
