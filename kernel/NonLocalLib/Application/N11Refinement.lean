module

public import NonLocalLib.Application.N11ExteriorSpectrum
public import NonLocalLib.Kernel.CornerGridSizes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — independently refined grids on one fixed polygon

The outer grid has spacing 1/m. The extra n layers occur inside the
origin cell. Every macro scale admits every grading depth. The exterior
bound may depend on m but is independent of n.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Refined

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Corner NonLocalLib.Kernel.Corner.Grid

variable {m n : ℕ} {t : ℝ}

def enumerate (m n : ℕ) := (Fintype.equivFin (Grid.Piece m n)).symm

def incidentCell (v : Label m n) := (enumerate m n).symm (attached v).choose

theorem attached_mem (v : Label m n) : v ∈ labels (enumerate m n (incidentCell v)) := by
  rw [incidentCell,Equiv.apply_symm_apply]
  exact (attached v).choose_spec

def functionAt (hm : 1 ≤ m) (v : Label m n) (p : Plane) := trial v (expand hm p)

theorem mesh_domain (hm : 1 ≤ m) (n : ℕ) :
    (⋃ i, Grid.scaled hm (enumerate m n i)) = tile .tip 1 := by
  rw [← scaled_total hm n]
  ext p
  simp only [mem_iUnion]
  exact ⟨fun ⟨i,h⟩ => ⟨enumerate m n i,h⟩,fun ⟨c,h⟩ =>
    ⟨(enumerate m n).symm c,by rwa [Equiv.apply_symm_apply]⟩⟩

def triangulation (hm : 1 ≤ m) (n : ℕ) (ht : t < 1) :
    Triangulation (functionAt (n:=n) hm) t 64 (2*scale n/m) (2/m) where
  count := Fintype.card (Grid.Piece m n)
  T i := Grid.scaled hm (enumerate m n i)
  c i := (expand hm).symm (base (enumerate m n i))
  size i := lengthBound (enumerate m n i)
  nodes i := labels (enumerate m n i)
  pos v := (expand hm).symm (point v)
  select := incidentCell
  compact _ := scaled_compact _ _
  convex _ := scaled_convex _ _
  separate _ _ h := scaled_disjoint _ ((enumerate m n).injective.ne h)
  first := div_pos (mul_pos (by norm_num) (scale_pos n)) (real_pos hm)
  shape := by norm_num
  bounds i := by
    obtain ⟨h₁,h₂⟩ := unit_bounds (enumerate m n i)
    exact ⟨div_le_div_of_nonneg_right (by linarith) (real_pos hm).le,
      div_le_div_of_nonneg_right (by linarith) (real_pos hm).le⟩
  inball _ := scaled_inball _ _
  diameter _ _ hp _ hq := scaled_diam _ hp hq
  localSize i j _ hv hw := by
    have ha := adjacent hv hw
    have hl := (scale_pos n).trans_le (unit_bounds (enumerate m n j)).1
    rw [lengthBound,lengthBound,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [ha,hl]) (real_pos hm).le
  number _ := labels_card _
  chosen := attached_mem
  vertex _ _ hv := by
    rw [Grid.scaled,Set.mem_preimage,Homeomorph.apply_symm_apply]
    exact point_mem hv
  measurable v := (trial_measurable hm v).comp (expand hm).continuous.measurable
  piecewise v i := by
    have hc := trial_cell_cont v (enumerate m n i)
    refine ⟨hc.comp (expand hm).continuous.continuousOn (fun _ h => h),?_⟩
    intro p hp z hz a ha hb
    rw [functionAt,expand_affine]
    exact trial_affine v (c:=enumerate m n i) hp hz ha hb
  range _ _ := trial_range _ _
  outside v p h := by
    rw [mesh_domain] at h
    exact trial_out hm v (fun he => h ((expand_mem hm).mp he))
  off _ i h _ hp := trial_off (c:=enumerate m n i) h hp
  values v w := by
    rw [functionAt,Homeomorph.apply_symm_apply,trial_nodes]
    by_cases h : v = w <;> simp [h]
  trace h := False.elim (ht.not_ge h)

theorem fixed_domain (hm : 1 ≤ m) (n : ℕ) (ht : t < 1) :
    (triangulation hm n ht).body = tile .tip 1 := mesh_domain hm n

theorem exterior (hm : 1 ≤ m) (n : ℕ) (ht : t < 1) :
    (triangulation hm n ht).ExteriorAtScale ((m:ℝ)+2) := by
  intro v p hp
  rw [fixed_domain]
  exact outside_ball hm (c:=enumerate m n (incidentCell v)) hp

theorem exact_sizes (hm : 1 ≤ m) (n : ℕ) (ht : t < 1) :
    IsLeast (Set.range (fun i => diam ((triangulation hm n ht).T i))) (√2*scale n/m) ∧
    IsGreatest (Set.range (fun i => diam ((triangulation hm n ht).T i))) (√2/m) := by
  have e : Set.range (fun i => diam ((triangulation hm n ht).T i)) =
      Set.range (fun c : Grid.Piece m n => diam (Grid.scaled hm c)) := by
    ext x
    exact ⟨fun ⟨i,h⟩ => ⟨enumerate m n i,h⟩,fun ⟨c,h⟩ =>
      ⟨(enumerate m n).symm c,by
        change diam (Grid.scaled hm (enumerate m n ((enumerate m n).symm c))) = x
        rwa [Equiv.apply_symm_apply]⟩⟩
  rw [e]
  exact scaled_extremes hm n

#print axioms triangulation
#print axioms exact_sizes
#print axioms exterior

end NonLocalLib.Application.N11.Critical.Refined
