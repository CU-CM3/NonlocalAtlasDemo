module

public import NonLocalLib.Application.F5StationaryRamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, bounds on an arbitrary touching polynomial
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

open NonLocalLib.Application.F5Density (Boundary)
variable {T : Space n →L[ℝ] Space n}

theorem test_slope_le (hx : Boundary x E)
    (h : ∀ᶠ y in 𝓝 x, signedDistance E y ≤ test x p T y) : ‖p‖ ≤ 1 := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun t : ℝ => x + (-t) • p) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hi.neg.smul_const p).const_add x
  have hl : Tendsto (fun t : ℝ => ‖p‖ + t * (⟪T p,p⟫/2)) (𝓝[>] 0) (𝓝 ‖p‖) := by
    simpa using (hi.mul_const (⟪T p,p⟫/2)).const_add ‖p‖
  have hh : ‖p‖^2 ≤ ‖p‖ := by
    refine ge_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin,ht.eventually h] with t ht' hy
    have ht'' : 0 < t := ht'
    have hc := (signed_lower hx _).trans hy
    rw [dist_eq_norm,test,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_pos ht'',real_inner_smul_right,real_inner_self_eq_norm_sq,map_smul,
      real_inner_smul_left,real_inner_smul_right] at hc
    exact (mul_le_mul_iff_right₀ ht'').mp (by linarith only [hc])
  nlinarith

def bendBound (T : X →L[ℝ] X) := ‖T‖ + 1

theorem bendBound_pos (T : X →L[ℝ] X) : 0 < bendBound T :=
  add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one

theorem test_le (p : X) (T : X →L[ℝ] X) (hy : y ∈ closedBall x r) :
    test x p T y ≤ ⟪p,y-x⟫ + bendBound T * r^2 := by
  have h : ‖y-x‖ ≤ r := by simpa [dist_eq_norm] using hy
  have hh := (real_inner_le_norm (T (y-x)) (y-x)).trans
    (mul_le_mul_of_nonneg_right (T.le_opNorm (y-x)) (norm_nonneg _))
  unfold test bendBound
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (norm_nonneg T),
    sq_nonneg r,mul_nonneg (norm_nonneg T) (sq_nonneg r)]

def height (x e y : X) := ⟪e,y-x⟫

theorem height_diff (x y z : X) (hu : ‖e‖ = 1) :
    height x e y - height x e z ≤ dist y z := by
  rw [height,height,← inner_sub_right,sub_sub_sub_cancel_right,dist_eq_norm]
  exact (real_inner_le_norm _ _).trans_eq (by rw [hu,one_mul])

theorem height_bounds (x y : X) (hu : ‖e‖ = 1) :
    |height x e y| ≤ ‖y-x‖ :=
  (abs_real_inner_le_norm _ _).trans_eq (by rw [hu,one_mul])

#print axioms test_slope_le

end NonLocalLib.Application.F5.ClassicalArea
