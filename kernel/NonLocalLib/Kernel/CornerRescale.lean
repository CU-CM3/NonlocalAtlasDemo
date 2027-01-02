module

public import NonLocalLib.Kernel.CornerTrial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scaling both parts onto the fixed unit triangle

The integer grid size m and the additional refinement depth n are
independent. A uniform change of coordinates leaves the incidence and
shape bounds unchanged.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner.Grid

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {m n : ℕ} {p z : Plane}

theorem real_pos (hm : 1 ≤ m) : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)

def expand (hm : 1 ≤ m) : Plane ≃ₜ Plane :=
  Homeomorph.smulOfNeZero (m:ℝ) (real_pos hm).ne'

theorem expand_dist (hm : 1 ≤ m) (p z : Plane) :
    dist (expand hm p) (expand hm z) = m * dist p z := by
  rw [expand,Homeomorph.smulOfNeZero_apply,dist_smul₀,
    Real.norm_of_nonneg (real_pos hm).le]

theorem expand_affine (hm : 1 ≤ m) (p z : Plane) (a b : ℝ) :
    expand hm (a • p + b • z) = a • expand hm p + b • expand hm z := by
  simp only [expand,Homeomorph.smulOfNeZero_apply]
  rw [smul_add,smul_comm (m:ℝ) a,smul_comm (m:ℝ) b]

theorem expand_mem (hm : 1 ≤ m) :
    expand hm p ∈ tile .tip m ↔ p ∈ tile .tip 1 := by
  have h := real_pos hm
  simp only [expand,Homeomorph.smulOfNeZero_apply,tile,mem_ofPred_eq,PiLp.smul_apply,
    smul_eq_mul,← mul_add,mul_nonneg_iff_of_pos_left h]
  have he : (m:ℝ) * (p 0+p 1) ≤ m ↔ p 0+p 1 ≤ 1 := by
    simpa only [mul_one] using
      (show (m:ℝ) * (p 0+p 1) ≤ m*1 ↔ p 0+p 1 ≤ 1 from mul_le_mul_iff_right₀ h)
  rw [he]

def scaled (hm : 1 ≤ m) (c : Piece m n) := (expand hm) ⁻¹' part c

def lengthBound (c : Piece m n) := 2*unitSize c/(m:ℝ)

theorem scaled_total (hm : 1 ≤ m) (n : ℕ) :
    (⋃ c : Piece m n, scaled hm c) = tile .tip 1 := by
  unfold scaled
  rw [← preimage_iUnion,union_parts hm]
  exact Set.ext fun _ => expand_mem hm

theorem scaled_disjoint (hm : 1 ≤ m) {c l : Piece m n} (h : c ≠ l) :
    Disjoint (interior (scaled hm c)) (interior (scaled hm l)) := by
  rw [scaled,scaled,← Homeomorph.preimage_interior,← Homeomorph.preimage_interior]
  exact Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp (parts_disjoint h) hx hy)

theorem scaled_convex (hm : 1 ≤ m) (c : Piece m n) : Convex ℝ (scaled hm c) := by
  intro p hp z hz a b ha hb h
  rw [scaled,mem_preimage,expand_affine]
  exact part_convex c hp hz ha hb h

theorem scaled_inball (hm : 1 ≤ m) (c : Piece m n) :
    closedBall ((expand hm).symm (base c)) (lengthBound c/64) ⊆ scaled hm c := by
  intro p hp
  apply part_inball c
  rw [mem_closedBall]
  have e := mem_closedBall.mp hp
  have h := real_pos hm
  rw [lengthBound,div_right_comm] at e
  have h' := (le_div_iff₀ h).mp e
  rw [mul_comm,← expand_dist hm,Homeomorph.apply_symm_apply] at h'
  exact h'

theorem scaled_diam (hm : 1 ≤ m) {c : Piece m n} (hp : p ∈ scaled hm c)
    (hz : z ∈ scaled hm c) : dist p z ≤ lengthBound c := by
  rw [lengthBound,le_div_iff₀ (real_pos hm),mul_comm,← expand_dist hm]
  exact part_diam hp hz

theorem length_pos (hm : 1 ≤ m) (c : Piece m n) : 0 < lengthBound c :=
  div_pos (mul_pos (by norm_num) ((scale_pos _).trans_le (unit_bounds c).1)) (real_pos hm)

theorem coordinate_sum (hm : 1 ≤ m) {c : Piece m n} (hp : p ∈ scaled hm c) :
    p 0+p 1 ≤ m*lengthBound c := by
  have h := real_pos hm
  rw [lengthBound,mul_div_cancel₀ _ h.ne']
  have hh : p ∈ tile .tip 1 := (expand_mem hm).mp (part_range hm hp)
  rcases c with c|q
  · have hi : expand hm p ∈ region c := hp
    have he : expand hm p 0 + expand hm p 1 ≤ radius c := (inside_tip hi).2.2
    simp only [expand,Homeomorph.smulOfNeZero_apply,PiLp.smul_apply,smul_eq_mul,← mul_add] at he
    have h' := le_mul_of_one_le_left (add_nonneg hh.1 hh.2.1) (show (1:ℝ) ≤ m by exact_mod_cast hm)
    rw [unitSize]
    linarith only [h',he,radius_pos c]
  rw [unitSize]
  linarith only [hh.2.2]

theorem outside_ball (hm : 1 ≤ m) {c : Piece m n} (hp : p ∈ scaled hm c) :
    ∃ x, ∀ y ∈ ball x (lengthBound c), y ∉ tile .tip 1 ∧
      y ∈ ball p (((m:ℝ)+2)*lengthBound c) := by
  let x := pt (-lengthBound c) 0
  have hl := length_pos hm c
  have h : p ∈ tile .tip 1 := (expand_mem hm).mp (part_range hm hp)
  have hd : dist p x ≤ (m:ℝ)*lengthBound c + lengthBound c := by
    refine (dist_add p x).trans ?_
    unfold x
    rw [pt_x,pt_y,sub_neg_eq_add,sub_zero,abs_of_nonneg h.2.1,
      abs_of_nonneg (add_nonneg h.1 hl.le)]
    linarith only [coordinate_sum hm hp]
  refine ⟨x,fun y hy => ⟨?_,?_⟩⟩
  · have hw := ((coord_bound y x).1.trans_lt (mem_ball.mp hy))
    simp only [x,pt_x,sub_neg_eq_add] at hw
    intro he
    linarith only [he.1,(abs_lt.mp hw).2]
  rw [mem_ball,dist_comm]
  have he := mem_ball.mp hy
  rw [dist_comm] at he
  linarith only [he,hd,dist_triangle p x y]

#print axioms scaled_total
#print axioms outside_ball

end NonLocalLib.Kernel.Corner.Grid
