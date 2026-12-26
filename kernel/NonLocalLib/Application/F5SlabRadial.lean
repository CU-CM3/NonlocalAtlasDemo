module

public import NonLocalLib.Application.F5SlabFlat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, pointwise and integral radial estimates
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

theorem roof_le (ht : 0 ≤ t) : roof t ≤ 1 := by
  rcases le_total 1 t with h|h
  · exact (roof_outer h).trans_le zero_le_one
  exact (mul_le_of_le_one_right (sub_nonneg.mpr h)
    (Real.smoothTransition.le_one _)).trans (sub_le_self _ ht)

theorem radial_le (x y : X) (r : ℝ) : radial x r y ≤ 1 :=
  roof_le (show 0 ≤ rarg x r y by unfold rarg; positivity)

theorem radial_inner (hr : 0 < r) (hy : y ∈ closedBall x (r/2)) :
    (1/2:ℝ) ≤ radial x r y := by
  have h : rarg x r y ≤ 1/2 := by
    rw [rarg,inv_mul_le_iff₀ (by positivity)]
    have hh : ‖y-x‖ ≤ r/2 := by simpa [dist_eq_norm] using hy
    linarith [pow_le_pow_left₀ (norm_nonneg _) hh 2,sq_pos_of_pos hr]
  rw [radial,Function.comp_apply,roof,Real.smoothTransition.one_of_one_le (by linarith),mul_one]
  linarith

theorem radial_compact (x : X) (hr : 0 < r) : HasCompactSupport (radial x r) :=
  (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _)
    (supported_ball (fun _ hy => radial_out hr hy))

theorem cost_integrable (x e : X) (hr : 0 < r) : Integrable (outward x e r) :=
  (applied_int (radial_weight x hr).smooth (radial_compact x hr)
    (show Continuous (fun _ : X => e) from continuous_const)).pos_part

theorem diff_radial_out (hr : 0 < r) (hy : y ∉ closedBall x r) :
    fderiv ℝ (radial x r) y = 0 := by
  ext v
  simp [radial_deriv,speed_out hr hy]

theorem diff_radial_bound (hM : 0 < M) (hb : ∀ t : ℝ, 0 ≤ t → roofSlope t ≤ M)
    (x y : X) (hr : 0 < r) : ‖fderiv ℝ (radial x r) y‖ ≤ 2*M/r := by
  by_cases hy : y ∈ closedBall x r
  · have h : ‖y-x‖ ≤ r := by simpa [dist_eq_norm] using hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    rw [Real.norm_eq_abs,radial_deriv,abs_mul,abs_neg,abs_of_nonneg (speed_nn _ _ _),
      abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (r^2)⁻¹),abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh := (abs_real_inner_le_norm (y-x) v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have hs : speed x r y ≤ M := hb (rarg x r y) (by unfold rarg; positivity)
    refine (mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh zero_le_two)
        (show 0 ≤ (r^2)⁻¹ by positivity)) hs (speed_nn _ _ _) (by positivity)).trans ?_
    field_simp
    exact le_rfl
  rw [diff_radial_out hr hy,norm_zero]
  positivity

#print axioms diff_radial_bound

end NonLocalLib.Application.F5.ClassicalArea
