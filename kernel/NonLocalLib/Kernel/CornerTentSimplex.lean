module

public import NonLocalLib.Kernel.CornerTent
public import NonLocalLib.Kernel.CornerCoverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Affine nodal functions on the outer grid

The same chart argument gives the support property and the bound of
three grid nodes per closed simplex.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner.Grid

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {m : ℕ} {q : Index m} {v p z : Plane}

def standard : Finset Plane := {pt 0 0,pt 1 0,pt 0 1}

theorem standard_card : standard.card ≤ 3 := by
  unfold standard
  exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ
    ((Finset.card_insert_le ..).trans (by simp)))

theorem standard_mem : v ∈ standard ↔ v = pt 0 0 ∨ v = pt 1 0 ∨ v = pt 0 1 := by
  simp only [standard,Finset.mem_insert,Finset.mem_singleton]

theorem standard_inside (h : v ∈ standard) : v ∈ tile .tip 1 := by
  rcases standard_mem.mp h with rfl|rfl|rfl <;> norm_num [tile]

theorem lattice_vertex (hv : gridPoint v) (hq : v ∈ simplex q) :
    chart q v ∈ standard := by
  have he : chart q v ∈ tile .tip 1 := hq
  obtain ⟨a,b,c⟩ := he
  exact standard_mem.mpr (integral_triangle (grid_chart q hv)
    (by linarith) (by linarith) (by linarith))

theorem tent_vanish (hv : gridPoint v) (hp : p ∈ simplex q) (ho : v ∉ simplex q) :
    tent v p = 0 := by
  rw [← tent_chart q]
  by_contra h
  exact ho (standard_inside (standard_mem.mpr (tent_support (grid_chart q hv) hp h)))

theorem affine_standard (hv : v ∈ standard) (hp : p ∈ tile .tip 1) (hz : z ∈ tile .tip 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    tent v (a • p + b • z) = a*tent v p + b*tent v z := by
  have hh := tile_convex _ _ hp hz ha hb he
  rcases standard_mem.mp hv with rfl|rfl|rfl
  · rw [tent_origin hh,tent_origin hp,tent_origin hz]
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [show b = 1-a by linarith]
    ring
  · rw [tent_east hh,tent_east hp,tent_east hz]
    rfl
  rw [tent_north hh,tent_north hp,tent_north hz]
  rfl

theorem tent_affine (hv : gridPoint v) (hp : p ∈ simplex q) (hz : z ∈ simplex q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    tent v (a • p + b • z) = a*tent v p + b*tent v z := by
  by_cases h : v ∈ simplex q
  · rw [← tent_chart q v p,← tent_chart q v z,← tent_chart q v (a • p + b • z),
      chart_affine q p z he]
    exact affine_standard (lattice_vertex hv h) hp hz ha hb he
  rw [tent_vanish hv hp h,tent_vanish hv hz h,
    tent_vanish hv (simplex_convex q hp hz ha hb he) h]
  ring

theorem tent_interface (hv : 2 ≤ v 0+v 1) (hp : p 0+p 1 = 1) : tent v p = 0 := by
  by_contra e
  linarith only [(abs_lt.mp (tent_near e).2.2).1,hv,hp]

#print axioms tent_vanish
#print axioms tent_affine

end NonLocalLib.Kernel.Corner.Grid
