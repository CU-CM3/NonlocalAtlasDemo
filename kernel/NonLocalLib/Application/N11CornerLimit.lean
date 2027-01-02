module

public import NonLocalLib.Application.N11CornerMatrix
public import NonLocalLib.Kernel.CornerDiameters
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — obstruction to two-sided spectral ratio estimates

With a fixed right triangle and 0 < s < 1/2, retain all the vertices.
Dyadic refinement at one corner keeps the global maximum diameter fixed.
It adds two degrees of freedom per layer. For every positive proposed
lower constant, both lower estimates eventually fail on this family.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Graded

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Corner Triangulation

variable {s : ℝ}

/-- The hypotheses involve the *actual* extreme Euclidean diameters. -/
theorem extreme_sizes (n : ℕ) (ht : 2*s < 1) :
    IsLeast (Set.range (fun i => diam ((mesh n ht).T i))) (√2 * scale n) ∧
    IsGreatest (Set.range (fun i => diam ((mesh n ht).T i))) (√2) := by
  obtain ⟨bounds,lo,hi⟩ := extremes n
  have reach (c : Cell n) : diam (region c) ∈ Set.range (fun i => diam ((mesh n ht).T i)) := by
    refine ⟨(cells n).symm c,?_⟩
    change diam (region (cells n ((cells n).symm c))) = _
    rw [Equiv.apply_symm_apply]
  refine ⟨⟨lo ▸ reach none,?_⟩,⟨hi ▸ reach (front 0),?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact (bounds (cells n i)).1
  rintro _ ⟨i,rfl⟩
  exact (bounds (cells n i)).2

theorem count_growth (hp : 0 < s) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B < (Fintype.card (Node n):ℝ)^s := by
  obtain ⟨N,hN⟩ := exists_nat_gt (|B| ^ s⁻¹)
  filter_upwards [eventually_ge_atTop N] with n hn
  have he : (N:ℝ) ≤ (Fintype.card (Node n):ℝ) := by
    rw [node_count]
    exact_mod_cast (show N ≤ 2*n+3 by omega)
  have h := rpow_lt_rpow (rpow_nonneg (abs_nonneg B) _) (hN.trans_le he) hp
  rw [rpow_inv_rpow (abs_nonneg B) hp.ne'] at h
  exact (le_abs_self B).trans_lt h

theorem corner_bounds (hp : 0 < s) (ht : 2*s < 1) (n : ℕ) :
    spectralRatio (assembled n ht) ≤ exteriorCost 2 (2*s) 64 4 *
      (√2/(√2*scale n))^((2:ℝ)-2*s) ∧
    spectralRatio (leftScaled n ht) ≤ exteriorCost 2 (2*s) 64 4 := by
  have e : √2/(√2*scale n) = 2/(2*scale n) := by
    have hs := scale_pos n
    field_simp
  rw [e]
  exact corner_ratios n ht hp

/-- Neither proposed lower estimate holds uniformly on these meshes.
This assertion concerns the spectral ratio of the left-scaled operator. -/
theorem lower_obstruction (hp : 0 < s) (ht : 2*s < 1) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      let N := (Fintype.card (Node n):ℝ)^s
      let H := √2/(√2*scale n)
      spectralRatio (assembled n ht) < c*H^((2:ℝ)-2*s)*N ∧
      spectralRatio (leftScaled n ht) < c*N := by
  filter_upwards [count_growth hp (exteriorCost 2 (2*s) 64 4 / c)] with n hn
  have he := (div_lt_iff₀ hc).mp hn
  rw [mul_comm _ c] at he
  obtain ⟨hu,hv⟩ := corner_bounds hp ht n
  refine ⟨hu.trans_lt ?_,hv.trans_lt he⟩
  have hs := scale_pos n
  rw [mul_right_comm c]
  exact mul_lt_mul_of_pos_right he (by positivity)

#print axioms extreme_sizes
#print axioms lower_obstruction

end NonLocalLib.Application.N11.Critical.Graded
