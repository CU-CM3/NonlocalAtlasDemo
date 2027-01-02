module

public import NonLocalLib.Kernel.CornerPairing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact extreme Euclidean diameters

The convenient bounds used for local estimates are not tight. Here the
actual maximum and minimum over all cells are attained on explicit edges,
and their ratio is exactly the ratio of the auxiliary bounds.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {n : ℕ} {r : ℝ}

theorem tile_upper (j : Shape) (hr : 0 < r) : diam (tile j r) ≤ √2 * r := by
  refine diam_le_of_forall_dist_le (by positivity) (fun p hp q hq => ?_)
  obtain ⟨a,b,c,d⟩ := bounds hp
  obtain ⟨e,f,g,h⟩ := bounds hq
  have hv : |p 0-q 0| ≤ r := abs_le.mpr ⟨by linarith,by linarith⟩
  have hw : |p 1-q 1| ≤ r := abs_le.mpr ⟨by linarith,by linarith⟩
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [distance,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),two_mul]
  exact add_le_add (sq_le_sq.mpr (hv.trans (le_abs_self _)))
    (sq_le_sq.mpr (hw.trans (le_abs_self _)))

theorem hypotenuse (j : Shape) (hr : 0 < r) (hj : j = .tip ∨ j = .outer) :
    diam (tile j r) = √2 * r := by
  have hx : pt r 0 ∈ tile j r := by
    rcases hj with rfl|rfl <;> simp only [tile,mem_ofPred_eq,pt_x,pt_y] <;>
      exact ⟨by linarith,by linarith,by linarith⟩
  have hy : pt 0 r ∈ tile j r := by
    rcases hj with rfl|rfl <;> simp only [tile,mem_ofPred_eq,pt_x,pt_y] <;>
      exact ⟨by linarith,by linarith,by linarith⟩
  apply le_antisymm (tile_upper j hr)
  refine le_trans ?_ (dist_le_diam_of_mem (tile_compact j hr).isBounded hx hy)
  apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
  rw [distance,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),pt_x,pt_x,pt_y,pt_y]
  exact le_of_eq (by ring)

theorem inner_lower (hr : 0 < r) : √2 * (r/2) ≤ diam (tile .innerRing r) := by
  have hx : pt (r/2) 0 ∈ tile .innerRing r := by
    simp only [tile,mem_ofPred_eq,pt_x,pt_y]
    exact ⟨by linarith,by linarith,by linarith⟩
  have hy : pt 0 r ∈ tile .innerRing r := by
    simp only [tile,mem_ofPred_eq,pt_x,pt_y]
    exact ⟨by linarith,by linarith,by linarith⟩
  refine le_trans ?_ (dist_le_diam_of_mem (tile_compact _ hr).isBounded hx hy)
  apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
  rw [distance,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),pt_x,pt_x,pt_y,pt_y]
  linarith only [sq_nonneg r]

theorem extremes (n : ℕ) :
    (∀ c : Cell n, diam (region c) ∈ Icc (√2 * scale n) (√2)) ∧
    diam (region (none : Cell n)) = √2 * scale n ∧
    diam (region (front (0 : Fin (n+1)))) = √2 := by
  refine ⟨fun c => ⟨?_,?_⟩,hypotenuse .tip (scale_pos n) (Or.inl rfl),?_⟩
  · rcases c with _|⟨i,b⟩
    · exact (hypotenuse .tip (scale_pos n) (Or.inl rfl)).ge
    cases b
    · refine le_trans ?_ (hypotenuse .outer (scale_pos i.val) (Or.inr rfl)).ge
      exact mul_le_mul_of_nonneg_left (scale_anti i.isLt.le) (sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left (scale_strict i.isLt) (sqrt_nonneg _)).trans
      (inner_lower (scale_pos i.val))
  · exact (tile_upper (kind c) (radius_pos c)).trans
      (mul_le_of_le_one_right (sqrt_nonneg _) (radius_between _).2)
  rw [region,hypotenuse _ (radius_pos _) (front_kind _),radius,front_index,Fin.val_zero,
    scale_zero,mul_one]

#print axioms extremes

end NonLocalLib.Kernel.Corner
