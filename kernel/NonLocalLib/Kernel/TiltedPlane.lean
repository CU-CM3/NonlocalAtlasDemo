module
public import NonLocalLib.Kernel.ChartBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tilting a tangent plane to control the shadow of a critical set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {e n : E} {T J : Set E} {N : E → E} {A : ℝ}

/-- The tilt makes the line transversal while keeping the cosine at most δ. -/
theorem tilt {δ : ℝ} (hd : 0 < δ) (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (ht : ⟪n,e⟫ = 0) :
    ∃ v : E, ‖v‖ = 1 ∧ ⟪v,e⟫ ≠ 0 ∧ |⟪v,e⟫| ≤ δ ∧
      ∀ z : E, |⟪n,z⟫| ≤ δ * ‖z‖ → |⟪v,z⟫| ≤ |⟪v,e⟫| * (2 * ‖z‖) := by
  let w := n + δ • e
  have h1 : 1 ≤ ‖w‖ := by
    have h := abs_real_inner_le_norm n w
    simpa [w,inner_add_right,real_inner_smul_right,ht,real_inner_self_eq_norm_sq,hn] using h
  have hp := zero_lt_one.trans_le h1
  have h2 : ⟪w,e⟫ = δ := by
    simp [w,inner_add_left,real_inner_smul_left,ht,he]
  refine ⟨‖w‖⁻¹ • w,?_,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · rw [real_inner_smul_left,h2]; exact mul_ne_zero (inv_ne_zero hp.ne') hd.ne'
  · rw [real_inner_smul_left,h2,abs_of_pos (mul_pos (inv_pos.mpr hp) hd)]
    exact mul_le_of_le_one_left hd.le (inv_le_one_of_one_le₀ h1)
  intro z hz
  rw [real_inner_smul_left,real_inner_smul_left,h2,abs_mul,abs_mul,abs_of_pos hd,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [show ⟪w,z⟫ = ⟪n,z⟫ + δ * ⟪e,z⟫ by simp [w,inner_add_left,real_inner_smul_left]]
  apply (abs_add_le _ _).trans
  have h := abs_real_inner_le_norm e z
  rw [he,one_mul] at h
  rw [abs_mul,abs_of_pos hd]
  linarith [mul_le_mul_of_nonneg_left h hd.le]

theorem tilted_lipschitz (he : ‖e‖ = 1) (ht : ⟪n,e⟫ ≠ 0)
    (hp : ∀ x ∈ T, ∀ y ∈ T, |⟪n,x-y⟫| ≤ |⟪n,e⟫| * (2 * ‖x-y‖)) :
    LipschitzOnWith 3 (hit e n 0) T := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hh : hit e n 0 x - hit e n 0 y = (x-y) + (-⟪n,x-y⟫/⟪n,e⟫) • e := by
    rw [hit,hit,zero_sub,zero_sub,inner_sub_right,neg_sub',sub_div,sub_smul]; abel
  rw [dist_eq_norm,hh,dist_eq_norm]
  apply (norm_add_le _ _).trans
  rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_div,abs_neg]
  have h := (div_le_iff₀' (abs_pos.mpr ht)).mpr (hp x hx y hy)
  norm_num
  linarith

#print axioms tilt
#print axioms tilted_lipschitz

end NonLocalLib.Kernel.Slicing
