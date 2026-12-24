module

public import NonLocalLib.Application.S12InterpolationLinear
public import NonLocalLib.Application.S12InterpolationImpulse
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Separable input and the tensor-product basis

On lattice impulses the axis interpolation operators yield
the product of the published one-dimensional factors.
The identity is valid in arbitrary finite dimension.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι]
variable {h x : ι → ℝ} {i j : ι} {u v : ScalarMap ι}

variable [Fintype ι]

def separable (h : ι → ℝ) (s : List ι) (g : ι → ℝ → ℝ) (x : ι → ℝ) :=
  ∏ j, if j ∈ s then interpolate (h j) (g j) (x j) else g j (x j)

theorem interpolate_mul (h : ℝ) (f : ℝ → ℝ) (a x : ℝ) :
    interpolate h (fun y => f y * a) x = interpolate h f x * a := by
  unfold interpolate value data
  ring

theorem separable_step {s : List ι} (ni : i ∉ s) (h : ι → ℝ) (g : ι → ℝ → ℝ) :
    V h i (separable h s g) = separable h (i::s) g := by
  funext x
  let b (j : ι) := if j ∈ s then interpolate (h j) (g j) (x j) else g j (x j)
  let a := ∏ j ∈ Finset.univ.erase i, b j
  have l : line i (separable h s g) x = fun t => g i t * a := by
    funext t
    unfold line separable
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [ni,ite_false,update_self]
    apply congrArg (g i t * ·)
    apply Finset.prod_congr rfl
    intro j hj
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  unfold V liftRow
  rw [l,interpolate_mul]
  symm
  unfold separable
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [List.mem_cons,eq_self,true_or,ite_true]
  apply congrArg (interpolate (h i) (g i) (x i) * ·)
  apply Finset.prod_congr rfl
  intro j hj
  simp only [(Finset.mem_erase.mp hj).1,false_or,b]

theorem separable_rule {s : List ι} (d : s.Nodup) (h : ι → ℝ) (g : ι → ℝ → ℝ) :
    tensor h s (fun y => ∏ i, g i (y i)) = separable h s g := by
  induction s with
  | nil => funext x; simp [tensor,separable]
  | cons i s ih =>
    obtain ⟨ni,ds⟩ := List.nodup_cons.mp d
    rw [tensor,ih ds,separable_step ni]

def axes (ι : Type*) [Fintype ι] := (Finset.univ : Finset ι).toList

def lattice (h : ι → ℝ) (k : ι → ℤ) (i : ι) := (k i : ℝ) * h i

def spike (h : ι → ℝ) (k : ι → ℤ) (x : ι → ℝ) :=
  ∏ i, impulse (h i) (k i) (x i)

def shape (h : ι → ℝ) (k : ι → ℤ) (x : ι → ℝ) :=
  ∏ i, phi (|x i - lattice h k i|/(2*h i))

theorem spike_rule (hh : ∀ i, 0 < h i) (k : ι → ℤ) :
    tensor h (axes ι) (spike h k) = shape h k := by
  have m : ∀ i, i ∈ axes ι := by simp [axes]
  rw [show spike h k = fun y => ∏ i, impulse (h i) (k i) (y i) by rfl]
  rw [separable_rule (s := axes ι) (Finset.nodup_toList _) h (fun i => impulse (h i) (k i))]
  funext y
  apply Finset.prod_congr rfl
  intro i _
  simp only [m i,ite_true,impulse_rule (hh i),factor,lattice]

omit [DecidableEq ι] in
theorem spike_at (hh : ∀ i, 0 < h i) (k j : ι → ℤ) :
    spike h k (lattice h j) = if j = k then 1 else 0 := by
  by_cases e : j = k
  · subst j
    simp [spike,lattice,impulse]
  rw [ite_eq_right e]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    ((impulse_sample (hh i) (k i) (j i)).trans (ite_eq_right hi))

#print axioms spike_rule

end NonLocalLib.Application.S12.Interpolation
