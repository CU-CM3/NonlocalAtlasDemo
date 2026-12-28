module

public import NonLocalLib.Application.I6FifthFootBall
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling normalized face weights by a mesh aspect ratio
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

variable {Q s h : ℝ} {K : Reference.Chart d h}

theorem cell_compare (hQ : 0 < Q) {w : Plane d} (hK : K.R.cell ⊆ ball w (Q*s))
    (hv : (U.lip:ℝ)*s ≤ 1/4) (hp : (1+U.lip*‖U.v‖)*s ≤ D.r/2) :
    volume.real K.R.cell ≤ (2*Q^d) * D.total := by
  apply le_trans (measureReal_mono hK measure_ball_lt_top.ne)
  have he : volume.real (ball w (Q*s)) = Q^d * volume.real (ball D.mid s) := by
    rw [Measure.addHaar_real_ball_center volume D.mid,measureReal_def,measureReal_def,
      Measure.addHaar_ball_mul_of_pos volume w hQ,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [Plane]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (D.lower_ball hv hp) (pow_nonneg hQ.le d)]

theorem point_bound (hQ : 0 < Q) {w : Plane d} (hK : K.R.cell ⊆ ball w (Q*s))
    (hv : (U.lip:ℝ)*s ≤ 1/4) (hp : (1+U.lip*‖U.v‖)*s ≤ D.r/2) (x : Plane d) :
    volume.real K.R.cell * |D.normalized x| ≤ 2*Q^d := by
  apply (mul_le_mul_of_nonneg_left (D.normal_bound x) K.R.pos.le).trans
  rw [← div_eq_mul_inv,div_le_iff₀ D.total_pos]
  exact D.cell_compare hQ hK hv hp

theorem weight_bound {p : Plane d} (h : dist p D.z ≤ Q * D.r) :
    (D.weight p)⁻¹ ≤ 4*(Q+1) := by
  rw [weight,inv_div,div_le_iff₀ (by linarith only [D.pos])]
  linarith

#print axioms point_bound

end Sheet.Disk

end NonLocalLib.Application.I6.Graded.Fifth
