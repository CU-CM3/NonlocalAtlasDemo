module

public import NonLocalLib.Application.I6FifthCoplanar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower control of the normalization by an ordinary ambient ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet.Disk
variable {U : Sheet d} (D : Disk U)


theorem foot_lip (U : Sheet d) (x y : Plane d) :
    dist (U.foot x) (U.foot y) ≤ (1+U.lip*‖U.v‖) * dist x y := by
  rw [foot,foot]
  apply (dist_sub_sub_le _ _ _ _).trans
  rw [dist_eq_norm (U.level x • U.v),← sub_smul,norm_smul,← dist_eq_norm]
  linarith only [mul_le_mul_of_nonneg_right (U.regular.dist_le_mul x y) (norm_nonneg U.v)]

theorem ball_subset {s : ℝ} (hv : (U.lip:ℝ)*s ≤ 1/4)
    (hp : (1+U.lip*‖U.v‖)*s ≤ D.r/2) :
    ball D.mid s ⊆ D.footRegion := by
  intro x hx
  have hs := mem_ball.mp hx
  have hl := (U.regular.dist_le_mul x D.mid).trans
    ((mul_le_mul_of_nonneg_left hs.le U.lip.coe_nonneg).trans hv)
  have hf := (foot_lip U x D.mid).trans_lt
    ((mul_lt_mul_of_pos_left hs (by positivity)).trans_le hp)
  rw [mid,U.foot_shift,U.foot_id D.member] at hf
  rw [mid,U.vertical,D.zero,zero_add,Real.dist_eq,abs_le] at hl
  exact ⟨⟨by linarith,by linarith⟩,hf⟩

theorem lower_ball {s : ℝ} (hv : (U.lip:ℝ)*s ≤ 1/4)
    (hp : (1+U.lip*‖U.v‖)*s ≤ D.r/2) :
    volume.real (ball D.mid s) / 2 ≤ D.total := by
  have hf : volume D.footRegion < ∞ :=
    (measure_mono D.footprint_subset).trans_lt (U.tube_compact 1).measure_lt_top
  exact le_trans (div_le_div_of_nonneg_right
    (measureReal_mono (D.ball_subset hv hp) hf.ne) zero_le_two) D.lower

#print axioms lower_ball

end Sheet.Disk

end NonLocalLib.Application.I6.Graded.Fifth
