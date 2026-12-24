module

public import NonLocalLib.Application.S12InterpolationContinuum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Coordinate reflections and vanishing odd fourth moments

Leng et al. (2020), pp. 7–9 and (70) on p. 26.
The symmetry used here permits independent coordinate
sign changes with weights preserved. Reflection through
the origin alone does not remove terms of type sᵢ³sⱼ.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

def reflected (A : Set ι) (s : ι → ℝ) (i : ι) := if i ∈ A then -s i else s i

def Invariant (ν : Measure (ι → ℝ)) : Prop :=
  ∀ (A : Set ι) (f : ScalarMap ι), (∫ s, f (reflected A s) ∂ν) = ∫ s, f s ∂ν

omit [DecidableEq ι] in
theorem reflected_length (A : Set ι) (s : ι → ℝ) :
    lengthSq (reflected A s) = lengthSq s := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ A <;> simp [reflected,h]

omit [DecidableEq ι] [Fintype ι] in
theorem Invariant.flip (a : Invariant ν) (f : ScalarMap ι) :
    (∫ s, f (-s) ∂ν) = ∫ s, f s ∂ν := by
  have h : reflected (Set.univ : Set ι) = Neg.neg := by
    funext s i
    simp [reflected]
  simpa only [h] using a Set.univ f

omit [DecidableEq ι] in
theorem fourth_odd (a : Invariant ν) {i j k l : ι} (ij : j ≠ i) (ik : k ≠ i) (il : l ≠ i) :
    fourth ν i j k l = 0 := by
  let g (s : ι → ℝ) := (s i*s j / lengthSq s)*(s k*s l)
  have e : (fun s => g (reflected {i} s)) = fun s => -g s := by
    funext s
    unfold g
    rw [reflected_length]
    simp [reflected,ij,ik,il]
    ring
  have b := a {i} g
  rw [e,integral_neg] at b
  change (∫ s, g s ∂ν) = 0
  linarith

omit [DecidableEq ι] in
theorem fourth_cross (ν : Measure (ι → ℝ)) (i j k l : ι) :
    fourth ν i j k l = fourth ν i k j l := by
  apply integral_congr_ae
  filter_upwards with s
  ring

omit [DecidableEq ι] in
theorem fourth_end (ν : Measure (ι → ℝ)) (i j k l : ι) :
    fourth ν i j k l = fourth ν i l k j := by
  apply integral_congr_ae
  filter_upwards with s
  ring

omit [DecidableEq ι] in
theorem fourth_rotate (ν : Measure (ι → ℝ)) (i j k l : ι) :
    fourth ν i j k l = fourth ν k l i j := by
  apply integral_congr_ae
  filter_upwards with s
  ring

omit [DecidableEq ι] in
theorem fourth_singleton (a : Invariant ν) (i : ι) {k l : ι} (h : k ≠ l) :
    fourth ν i i k l = 0 := by
  rw [fourth_rotate]
  by_cases e : i = k
  · subst k
    rw [fourth_cross,fourth_rotate]
    exact fourth_odd a h h h
  exact fourth_odd a h.symm e e

#print axioms fourth_odd

end NonLocalLib.Application.S12.Interpolation
