module

public import NonLocalLib.Kernel.CornerGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Nodal functions on the triangular lattice

A lattice vertex has a hexagonal support. In the chart of any one cell,
its function is either zero or one of the three barycentric coordinates.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner.Grid

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {m : ℕ} {p v : Plane}

def gridPoint (v : Plane) := ∃ i j : ℤ, v = pt i j

def tent (v p : Plane) : ℝ :=
  max 0 (1 - max (max |p 0-v 0| |p 1-v 1|) |(p 0-v 0)+(p 1-v 1)|)

theorem tent_continuous (v : Plane) : Continuous (tent v) := by unfold tent; fun_prop

theorem tent_range (v p : Plane) : tent v p ∈ Icc (0:ℝ) 1 := by
  refine ⟨le_max_left ..,max_le zero_le_one ?_⟩
  exact sub_le_self _ (le_max_of_le_right (abs_nonneg _))

@[simp] theorem tent_self (v : Plane) : tent v v = 1 := by simp [tent]

theorem tent_near (h : tent v p ≠ 0) :
    |p 0-v 0| < 1 ∧ |p 1-v 1| < 1 ∧ |(p 0-v 0)+(p 1-v 1)| < 1 := by
  have hh := lt_of_le_of_ne (tent_range v p).1 (Ne.symm h)
  rw [tent,lt_max_iff] at hh
  have e := sub_pos.mp (hh.resolve_left (lt_irrefl _))
  rw [max_lt_iff,max_lt_iff] at e
  exact ⟨e.1.1,e.1.2,e.2⟩

theorem tent_cardinal (hv : gridPoint v) (hp : gridPoint p) (h : tent v p ≠ 0) :
    v = p := by
  obtain ⟨x,y,h⟩ := tent_near h
  obtain ⟨i,j,rfl⟩ := hv
  obtain ⟨k,l,rfl⟩ := hp
  have a : |k-i| < 1 := by simp only [pt_x] at x; exact_mod_cast x
  have b : |l-j| < 1 := by simp only [pt_y] at y; exact_mod_cast y
  rw [abs_lt] at a b
  rw [show k = i by omega,show l = j by omega]

theorem grid_chart (q : Index m) (hv : gridPoint v) : gridPoint (chart q v) := by
  obtain ⟨i,j,rfl⟩ := hv
  unfold chart
  split
  · refine ⟨q.i+1-i,q.j+1-j,?_⟩
    ext k
    fin_cases k <;> simp
  refine ⟨i-q.i,j-q.j,?_⟩
  ext k
  fin_cases k <;> simp

theorem tent_chart (q : Index m) (v p : Plane) :
    tent (chart q v) (chart q p) = tent v p := by
  unfold chart tent
  split
  · simp only [PiLp.sub_apply,sub_sub_sub_cancel_left]
    rw [abs_sub_comm (v 0),abs_sub_comm (v 1),
      show v 0-p 0+(v 1-p 1) = -(p 0-v 0+(p 1-v 1)) by ring,abs_neg]
  simp only [PiLp.sub_apply,sub_sub_sub_cancel_right]

theorem integral_triangle (hv : gridPoint v)
    (h₁ : -1 < v 0) (h₂ : -1 < v 1) (h₃ : v 0+v 1 < 2) :
    v = pt 0 0 ∨ v = pt 1 0 ∨ v = pt 0 1 := by
  obtain ⟨i,j,rfl⟩ := hv
  simp only [pt_x,pt_y] at h₁ h₂ h₃
  have hx : -1 < i := by exact_mod_cast h₁
  have hy : -1 < j := by exact_mod_cast h₂
  have hz : i+j < 2 := by exact_mod_cast h₃
  rcases (show (i=0 ∧ j=0) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=1) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem tent_support (hv : gridPoint v) (hp : p ∈ tile .tip 1)
    (h : tent v p ≠ 0) : v = pt 0 0 ∨ v = pt 1 0 ∨ v = pt 0 1 := by
  obtain ⟨a,b,c⟩ := tent_near h
  rw [abs_lt] at a b c
  obtain ⟨x,y,e⟩ := hp
  exact integral_triangle hv (by linarith) (by linarith) (by linarith)

theorem tent_origin (hp : p ∈ tile .tip 1) : tent (pt 0 0) p = 1-p 0-p 1 := by
  obtain ⟨x,y,e⟩ := hp
  simp only [tent,pt_x,pt_y,sub_zero,abs_of_nonneg x,abs_of_nonneg y,
    abs_of_nonneg (add_nonneg x y)]
  rw [max_eq_right (max_le (by linarith) (by linarith)),max_eq_right (by linarith)]
  ring

theorem tent_east (hp : p ∈ tile .tip 1) : tent (pt 1 0) p = p 0 := by
  obtain ⟨x,y,e⟩ := hp
  simp only [tent,pt_x,pt_y,sub_zero,abs_of_nonneg y,
    abs_of_nonpos (show p 0-1 ≤ 0 by linarith),
    abs_of_nonpos (show p 0-1+p 1 ≤ 0 by linarith)]
  rw [max_eq_left (show p 1 ≤ -(p 0-1) by linarith),
    max_eq_left (show -(p 0-1+p 1) ≤ -(p 0-1) by linarith),
    max_eq_right (by linarith)]
  ring

theorem tent_north (hp : p ∈ tile .tip 1) : tent (pt 0 1) p = p 1 := by
  obtain ⟨x,y,e⟩ := hp
  simp only [tent,pt_x,pt_y,sub_zero,abs_of_nonneg x,
    abs_of_nonpos (show p 1-1 ≤ 0 by linarith),
    abs_of_nonpos (show p 0+(p 1-1) ≤ 0 by linarith)]
  rw [max_eq_right (show p 0 ≤ -(p 1-1) by linarith),
    max_eq_left (show -(p 0+(p 1-1)) ≤ -(p 1-1) by linarith),
    max_eq_right (by linarith)]
  ring

#print axioms tent_support
#print axioms tent_chart

end NonLocalLib.Kernel.Corner.Grid
