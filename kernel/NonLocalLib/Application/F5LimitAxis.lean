module

public import NonLocalLib.Application.F5LimitRise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normalized exterior normal of a scaled quadratic test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

def axis (a B : ℝ) (e w q x : X) := a • w + (4*a*B) • (q-x) - e

theorem axis_bound (he : ‖e‖=1) (ha : 0 < a) (hb : 0 < B)
    (hm : a*(‖w‖+4*B*r) < 1/2) (hx : dist q x < r/8) :
    1/2 ≤ ‖axis a B e w q x‖ := by
  rw [dist_eq_norm] at hx
  have h₁ := norm_add_le (a • w) ((4*a*B) • (q-x))
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg (by positivity : 0 ≤ 4*a*B)] at h₁
  have h₂ := norm_sub_norm_le e (a • w+(4*a*B) • (q-x))
  rw [he,norm_sub_rev e] at h₂
  have h₃ : ‖q-x‖ ≤ r := by linarith [norm_nonneg (q-x)]
  unfold axis
  linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 4*a*B by positivity)]

theorem adjusted_delta (e w x q z : X) (B α : ℝ) (j : ℕ) :
    amplitude α j * (adjusted (height e α j) x w B (q+z) -
      adjusted (height e α j) x w B q) =
      -⟪axis (amplitude α j) B e w q x,z⟫ - (2*amplitude α j*B)*‖z‖^2 := by
  have ha := amp_pos α j
  unfold adjusted height axis
  rw [show q+z-x=q-x+z by abel,norm_add_sq_real]
  simp only [inner_add_right,inner_sub_left,inner_add_left,real_inner_smul_left]
  field_simp
  ring

theorem normalized_axis (he : ‖e‖=1) (hb : 0 < B)
    (hm : amplitude α j*(‖w‖+4*B*r) < 1/2) (hx : dist q x < r/8) :
    ∃ u : X, ‖u‖=1 ∧ ∀ z : X, ⟪u,z⟫ < -(2*(2*amplitude α j*B))*‖z‖^2 →
      adjusted (height e α j) x w B q < adjusted (height e α j) x w B (q+z) := by
  let m := axis (amplitude α j) B e w q x
  have ha := amp_pos α j
  have hu : 1/2 ≤ ‖m‖ := axis_bound he ha hb hm hx
  have hp : 0 < ‖m‖ := by linarith
  refine ⟨‖m‖⁻¹ • m,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖m‖⁻¹),inv_mul_cancel₀ hp.ne']
  intro z hz
  rw [real_inner_smul_left,inv_mul_lt_iff₀ hp] at hz
  apply sub_pos.mp
  apply (mul_pos_iff_of_pos_left ha).mp
  rw [adjusted_delta]
  change 0 < -⟪m,z⟫ - (2*amplitude α j*B)*‖z‖^2
  linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ 4*amplitude α j*B*‖z‖^2 by positivity)]

end NonLocalLib.Application.F5.Passage
