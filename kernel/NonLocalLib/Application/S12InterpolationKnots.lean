module

public import NonLocalLib.Application.S12InterpolationTaylor
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Differentiating the assembled spline at grid interfaces

The two closed cells meeting at an integer have identical
endpoint values through the second derivative. A derivative
within each cell thus yields an ordinary derivative there.
Negative as well as positive integer cells are included.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

def patch (P : ℤ → ℝ → ℝ) (x : ℝ) := P ⌊x⌋ (x - ⌊x⌋)

def Match (P : ℤ → ℝ → ℝ) : Prop := ∀ n, P n 1 = P (n+1) 0

variable {P Q : ℤ → ℝ → ℝ} {n : ℤ} {x : ℝ}

theorem on_cell (p : Match P) (hx : x ∈ Icc (n:ℝ) (n+1)) :
    patch P x = P n (x-n) := by
  unfold patch
  rcases hx.2.eq_or_lt with e|lt
  · have k : x = ((n+1:ℤ):ℝ) := by simpa using e
    rw [k,Int.floor_intCast,sub_self,Int.cast_add,Int.cast_one,add_sub_cancel_left,p]
  rw [Int.floor_eq_iff.mpr ⟨hx.1,lt⟩]

theorem patch_diff (p : Match P) (q : Match Q) (d : ∀ n, Diff (P n) (Q n)) :
    Diff (patch P) (patch Q) := by
  intro x
  have localD (n : ℤ) (hx : x ∈ Icc (n:ℝ) (n+1)) :
      HasDerivWithinAt (patch P) (patch Q x) (Icc (n:ℝ) (n+1)) x := by
    rw [on_cell q hx]
    have h : HasDerivAt (fun t => P n (t-n)) (Q n (x-n)) x := by
      simpa only [comp_def,mul_one] using!
        (d n (x-n)).comp x ((hasDerivAt_id' x).sub_const (n:ℝ))
    exact h.hasDerivWithinAt.congr (fun _ he => on_cell p he) (on_cell p hx)
  let n := ⌊x⌋
  have l : (n:ℝ) ≤ x := Int.floor_le _
  have r : x < (n:ℝ)+1 := Int.lt_floor_add_one _
  have right := localD n ⟨l,r.le⟩
  rcases l.eq_or_lt with e|lt
  · have c : ((n-1:ℤ):ℝ) = (n:ℝ)-1 := by simp
    have left := localD (n-1) (by rw [c]; exact ⟨by linarith,by linarith⟩)
    rw [c,sub_add_cancel] at left
    exact (left.union right).hasDerivAt
      (mem_of_superset (Icc_mem_nhds (by linarith : (n:ℝ)-1 < x) r)
        Icc_subset_Icc_union_Icc)
  exact right.hasDerivAt (Icc_mem_nhds lt r)

def nodes (h : ℝ) (f : ℝ → ℝ) (n : ℤ) (j : ℝ) := f (((n:ℝ)+j)*h)

def row (D : ℝ → (ℝ → ℝ) → ℝ) (h : ℝ) (f : ℝ → ℝ) (n : ℤ) (t : ℝ) :=
  D t (nodes h f n)

theorem match_value (h : ℝ) (f : ℝ → ℝ) : Match (row value h f) := by
  intro n
  simp [row,value,nodes]
  ring_nf

theorem match_slope (h : ℝ) (f : ℝ → ℝ) : Match (row slope h f) := by
  intro n
  simp [row,NonLocalLib.Kernel.CubicSpline.slope,nodes]
  ring_nf

theorem match_curvature (h : ℝ) (f : ℝ → ℝ) : Match (row curvature h f) := by
  intro n
  simp [row,curvature,nodes]
  ring_nf

#print axioms patch_diff

end NonLocalLib.Application.S12.Interpolation
