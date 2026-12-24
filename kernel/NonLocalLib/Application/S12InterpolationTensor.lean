module

public import NonLocalLib.Application.S12InterpolationOther
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Tensor assembly by independent axes

The axis order is immaterial since different-coordinate
operators commute. Derivatives in an untouched coordinate
pass through any number of sampled axes.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι]
variable {h x : ι → ℝ} {i j : ι} {u v : ScalarMap ι}

def tensor (h : ι → ℝ) : List ι → ScalarMap ι → ScalarMap ι
  | [], u => u
  | i::s, u => V h i (tensor h s u)

variable {s r : List ι}

theorem tensor_append (h : ι → ℝ) (s r : List ι) (u : ScalarMap ι) :
    tensor h (s ++ r) u = tensor h s (tensor h r u) := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.cons_append,tensor,tensor,ih]

theorem permute (e : s.Perm r) (h : ι → ℝ) (u : ScalarMap ι) :
    tensor h s u = tensor h r u := by
  induction e with
  | nil => rfl
  | cons i _ ih => rw [tensor,tensor,ih]
  | swap i j l =>
    by_cases n : j = i
    · rw [n]
    rw [tensor,tensor,tensor,tensor,V_comm n]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Partial.outside (a : Partial i u v) (n : i ∉ s) (h : ι → ℝ) :
    Partial i (tensor h s u) (tensor h s v) := by
  induction s with
  | nil => exact a
  | cons j s ih =>
    rw [tensor,tensor]
    have k := not_or.mp (mt List.mem_cons.mpr n)
    exact (ih k.2).off_V k.1 h

theorem isolate (d : s.Nodup) (m : i ∈ s) :
    ∃ r : List ι, s.Perm (r ++ [i]) ∧ r.Nodup ∧ i ∉ r ∧ r.length ≤ s.length := by
  have p := List.perm_cons_erase m
  have k := List.nodup_cons.mp (p.nodup_iff.mp d)
  exact ⟨s.erase i,p.trans (List.perm_append_singleton _ _).symm,k.2,k.1,
    by rw [p.length_eq]; simp⟩

theorem isolate_pair (d : s.Nodup) (a : i ∈ s) (b : j ∈ s) (ne : i ≠ j) :
    ∃ r : List ι, s.Perm (r ++ [i,j]) ∧ i ∉ r ∧ j ∉ r ∧ r.length ≤ s.length := by
  obtain ⟨t,pt,dt,nt,lt⟩ := isolate d b
  have ti : i ∈ t := by
    have z := pt.mem_iff.mp a
    simpa [ne] using z
  obtain ⟨r,pr,_,nr,lr⟩ := isolate dt ti
  have nj : j ∉ r := fun hj => nt (pr.mem_iff.mpr (List.mem_append_left _ hj))
  refine ⟨r,?_,nr,nj,lr.trans lt⟩
  simpa only [List.append_assoc,List.singleton_append] using pt.trans (pr.append_right [j])

#print axioms permute

end NonLocalLib.Application.S12.Interpolation
