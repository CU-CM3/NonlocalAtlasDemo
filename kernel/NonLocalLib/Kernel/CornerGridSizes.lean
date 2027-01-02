module

public import NonLocalLib.Kernel.CornerRescale
public import NonLocalLib.Kernel.CornerDiameters
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Diameters after uniform refinement and corner grading

Both extrema are attained. The largest diameter depends only on m
and the ratio of the largest to the smallest depends only on n.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Corner.Grid

open Real Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {m n : ℕ}

theorem grid_diam (q : Index m) : diam (simplex q) = √2 := by
  have he : diam (tile .tip 1) = √2 := by
    simpa only [mul_one] using hypotenuse .tip zero_lt_one (Or.inl rfl)
  rw [← he]
  refine le_antisymm (diam_le_of_forall_dist_le diam_nonneg ?_)
    (diam_le_of_forall_dist_le diam_nonneg ?_)
  · intro p hp z hz
    rw [← chart_dist q]
    exact dist_le_diam_of_mem (tile_compact _ zero_lt_one).isBounded hp hz
  intro p hp z hz
  have hp' : place q p ∈ simplex q := by simpa only [simplex,mem_preimage,chart_place] using hp
  have hz' : place q z ∈ simplex q := by simpa only [simplex,mem_preimage,chart_place] using hz
  have h := dist_le_diam_of_mem (simplex_compact q).isBounded hp' hz'
  rwa [← chart_dist q,chart_place,chart_place] at h

theorem scaled_compact (hm : 1 ≤ m) (c : Piece m n) : IsCompact (scaled hm c) :=
  (expand hm).isCompact_preimage.mpr (part_compact c)

theorem scaled_exact (hm : 1 ≤ m) (c : Piece m n) :
    diam (scaled hm c) = diam (part c) / m := by
  have h := real_pos hm
  refine le_antisymm (diam_le_of_forall_dist_le (div_nonneg diam_nonneg h.le) ?_) ?_
  · intro p hp z hz
    rw [le_div_iff₀ h,mul_comm,← expand_dist hm]
    exact dist_le_diam_of_mem (part_compact c).isBounded hp hz
  rw [div_le_iff₀ h,mul_comm]
  refine diam_le_of_forall_dist_le (mul_nonneg h.le diam_nonneg) ?_
  intro p hp z hz
  have hp' : (expand hm).symm p ∈ scaled hm c := by
    simpa only [scaled,mem_preimage,Homeomorph.apply_symm_apply] using hp
  have hz' : (expand hm).symm z ∈ scaled hm c := by
    simpa only [scaled,mem_preimage,Homeomorph.apply_symm_apply] using hz
  have he := mul_le_mul_of_nonneg_left
    (dist_le_diam_of_mem (scaled_compact hm c).isBounded hp' hz') h.le
  rwa [← expand_dist hm,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at he

theorem scaled_extremes (hm : 1 ≤ m) (n : ℕ) :
    IsLeast (Set.range (fun c : Piece m n => diam (scaled hm c))) (√2 * scale n / m) ∧
    IsGreatest (Set.range (fun c : Piece m n => diam (scaled hm c))) (√2 / m) := by
  obtain ⟨hb,hl,hh⟩ := extremes n
  have h (c : Piece m n) : diam (part c) ∈ Icc (√2 * scale n) (√2) := by
    rcases c with c|q
    · exact hb c
    rw [part,grid_diam]
    exact ⟨mul_le_of_le_one_right (sqrt_nonneg _) ((scale_anti (Nat.zero_le n)).trans_eq
      scale_zero),le_rfl⟩
  refine ⟨⟨⟨.inl none,?_⟩,?_⟩,⟨⟨.inl (front 0),?_⟩,?_⟩⟩
  · simp only [scaled_exact,part,hl]
  · rintro _ ⟨c,rfl⟩
    simp only [scaled_exact]
    exact div_le_div_of_nonneg_right (h c).1 (real_pos hm).le
  · simp only [scaled_exact,part,hh]
  rintro _ ⟨c,rfl⟩
  simp only [scaled_exact]
  exact div_le_div_of_nonneg_right (h c).2 (real_pos hm).le

#print axioms grid_diam
#print axioms scaled_extremes

end NonLocalLib.Kernel.Corner.Grid
