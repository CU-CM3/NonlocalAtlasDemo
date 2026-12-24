module

public import NonLocalLib.Application.S12InterpolationTensor
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Linearity and locality of the tensor rule

Only the four candidate lattice sites on each active axis
can affect the value. This permits a finite expansion
in lattice impulses without requiring summability of the
sampled function across the whole lattice.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι]
variable {h x : ι → ℝ} {i j : ι} {u v : ScalarMap ι}

theorem V_scale (h : ι → ℝ) (i : ι) (u : ScalarMap ι) (a : ℝ) :
    V h i (fun y => u y * a) = fun y => V h i u y * a := by
  funext x
  simp only [V,liftRow,interpolate,value,data,line]
  ring

theorem tensor_scale (h : ι → ℝ) (s : List ι) (u : ScalarMap ι) (a : ℝ) :
    tensor h s (fun y => u y * a) = fun y => tensor h s u y * a := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [tensor,ih,V_scale];rfl

theorem tensor_sub (h : ι → ℝ) (s : List ι) (u v : ScalarMap ι) :
    tensor h s (u-v) = tensor h s u - tensor h s v := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [tensor,ih,V_sub];rfl

theorem tensor_sum {κ : Type*} (h : ι → ℝ) (s : List ι) (a : Finset κ)
    (f : κ → ScalarMap ι) :
    tensor h s (fun y => ∑ k ∈ a, f k y) = fun y => ∑ k ∈ a, tensor h s (f k) y := by
  have z : tensor h s 0 = 0 := by simpa using tensor_sub h s 0 0
  induction a using Finset.induction_on with
  | empty => simpa using! z
  | @insert k a ha ih =>
    have add (u v : ScalarMap ι) : tensor h s (u+v) = tensor h s u + tensor h s v := by
      apply sub_eq_iff_eq_add.mp
      rw [← tensor_sub,add_sub_cancel_right]
    simp only [Finset.sum_insert ha]
    change tensor h s (f k + (fun y => ∑ l ∈ a, f l y)) = _
    rw [add,ih]
    rfl

def sampled (h x y : ℝ) : Prop :=
  ∃ k : ℤ, knot h x - 1 ≤ k ∧ k ≤ knot h x + 2 ∧ y = (k:ℝ)*h

theorem sampled_nodes (h x : ℝ) (j : ℤ) (l : -1 ≤ j) (r : j ≤ 2) :
    sampled h x (atNode h x j) :=
  ⟨knot h x + j,by omega,by omega,by simp [atNode]⟩

theorem respects (h : ι → ℝ) (i : ι) (x : ι → ℝ)
    (eq : ∀ t, sampled (h i) (x i) t → u (update x i t) = v (update x i t)) :
    V h i u x = V h i v x := by
  have e (j : ℤ) (l : -1 ≤ j) (r : j ≤ 2) := eq _ (sampled_nodes (h i) (x i) j l r)
  have a := e (-1) (by decide) (by decide)
  have b := e 0 (by decide) (by decide)
  have c := e 1 (by decide) (by decide)
  have d := e 2 (by decide) (by decide)
  push_cast at a b c d
  simp only [V,liftRow,interpolate,value,data,line,a,b,c,d]

theorem local_tensor {s : List ι} (d : s.Nodup)
    (eq : ∀ y, (∀ i ∈ s, sampled (h i) (x i) (y i)) →
      (∀ i ∉ s, y i = x i) → u y = v y) :
    tensor h s u x = tensor h s v x := by
  induction s generalizing x with
  | nil => exact eq x (by simp) (by simp)
  | cons i s ih =>
    obtain ⟨ni,ds⟩ := List.nodup_cons.mp d
    rw [tensor,tensor]
    apply respects
    intro t ht
    apply ih ds
    intro y chosen fixed
    apply eq y
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|e
      · rw [fixed _ ni,update_self]; exact ht
      have ne := ne_of_mem_of_not_mem e ni
      simpa only [update_of_ne ne] using chosen j e
    intro j hj
    have ne := not_or.mp (mt List.mem_cons.mpr hj)
    exact (fixed j ne.2).trans (update_of_ne ne.1 _ _)

#print axioms local_tensor

end NonLocalLib.Application.S12.Interpolation
