module

public import NonLocalLib.Application.N11ExteriorSpectrum
public import NonLocalLib.Kernel.CornerInterpolant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — an explicit locally quasi-uniform mesh with arbitrary grading

Use all vertices as degrees of freedom, as required on p. 7 when s < 1/2.
Each layer leaves a half-sized triangle at the origin. The zero-extension
basis is the continuous nodal interpolant on the closed triangle.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Graded

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Corner

variable {n : ℕ} {t : ℝ}

def cells (n : ℕ) := (Fintype.equivFin (Cell n)).symm

def chosen (v : Node n) := (cells n).symm (incident v).choose

theorem chosen_mem (v : Node n) : v ∈ vertices (cells n (chosen v)) := by
  rw [chosen,Equiv.apply_symm_apply]
  exact (incident v).choose_spec

theorem all_cells (n : ℕ) :
    (⋃ i, region (cells n i)) = tile .tip 1 := by
  rw [← union_eq n]
  ext p
  simp only [mem_iUnion]
  exact ⟨fun ⟨i,h⟩ => ⟨cells n i,h⟩,fun ⟨c,h⟩ =>
    ⟨(cells n).symm c,by rwa [Equiv.apply_symm_apply]⟩⟩

/-- The same constants apply at all depths. The size bounds 2r use
the l¹ estimate for Euclidean distance. -/
def mesh (n : ℕ) (ht : t < 1) :
    Triangulation (basis (n:=n)) t 64 (2*scale n) 2 where
  count := Fintype.card (Cell n)
  T i := region (cells n i)
  c i := center (kind (cells n i)) (radius (cells n i))
  size i := 2*radius (cells n i)
  nodes i := vertices (cells n i)
  pos := location
  select := chosen
  compact _ := tile_compact _ (radius_pos _)
  convex _ := tile_convex _ _
  separate _ _ h := regions_disjoint ((cells n).injective.ne h)
  first := mul_pos (by norm_num) (scale_pos _)
  shape := by norm_num
  bounds i := by
    obtain ⟨h₁,h₂⟩ := radius_between (cells n i)
    exact ⟨by linarith,by linarith⟩
  inball i := tile_inball _ (radius_pos _)
  diameter _ _ h _ e := tile_diameter h e
  localSize _ l _ h e := by
    linarith only [shared_bound h e,radius_pos (cells n l)]
  number _ := (three _).le
  chosen := chosen_mem
  vertex _ _ h := vertex_mem h
  measurable _ := interpolate_measurable _
  piecewise _ _ := ⟨interpolate_cell_continuous _ _,fun _ h _ e _ h₀ h₁ =>
    interpolate_affine _ h e h₀ h₁⟩
  range := basis_bounds
  outside _ _ h := outside _ (by rwa [← all_cells n])
  off _ _ h _ e := basis_off h e
  values i j := by
    by_cases h : i = j <;> simp [basis_vertex,h]
  trace h := False.elim (ht.not_ge h)

theorem domain (n : ℕ) (ht : t < 1) : (mesh n ht).body = tile .tip 1 := all_cells n

theorem exterior {c : Cell n} {p : Plane} (hp : p ∈ region c) :
    ∃ z, ∀ y ∈ ball z (2*radius c), y ∉ tile .tip 1 ∧ y ∈ ball p (4*(2*radius c)) := by
  let z := pt (-(2*radius c)) 0
  obtain ⟨hx,hy,hx',hy'⟩ := bounds hp
  have hr := radius_pos c
  have hd : dist p z ≤ 4*radius c := by
    apply (dist_add p z).trans
    simp only [z,pt_x,pt_y,sub_neg_eq_add,sub_zero,abs_of_nonneg hy,
      abs_of_nonneg (show 0 ≤ p 0+2*radius c by positivity)]
    linarith
  refine ⟨z,fun y h => ⟨?_,?_⟩⟩
  · have he := ((coord_bound y z).1.trans_lt (mem_ball.mp h))
    simp only [z,pt_x,sub_neg_eq_add] at he
    intro h'
    linarith only [(show 0 ≤ y 0 from h'.1),(abs_lt.mp he).2]
  rw [mem_ball,dist_comm]
  have he := mem_ball.mp h
  rw [dist_comm] at he
  linarith only [dist_triangle p z y,hd,he,hr]

theorem local_exterior (n : ℕ) (ht : t < 1) : (mesh n ht).ExteriorAtScale 4 := by
  intro i p hp
  rw [domain]
  exact exterior (c:=cells n (chosen i)) hp

#print axioms mesh
#print axioms domain
#print axioms local_exterior

end NonLocalLib.Application.N11.Critical.Graded
