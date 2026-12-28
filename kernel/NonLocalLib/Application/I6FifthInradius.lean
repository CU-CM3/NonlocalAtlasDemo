module

public import NonLocalLib.Application.I6FifthLinearCell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical gradient bound for barycentric shapes from an inscribed ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
open scoped Classical
variable {d : ℕ} {h C : ℝ} {K : Reference.Chart d h} {σ : Type*} {v : σ → Plane d}
namespace LinearCell
variable (L : LinearCell K C v)


include L in
theorem rad_pos : 0 < h/C := div_pos L.positive (zero_lt_one.trans_le L.large)

include L in
theorem ball_step (g : Plane d) (hg : g ≠ 0) (z : Plane d) :
    z + (h/C / ‖g‖) • g ∈ closedBall z (h/C) := by
  have hp := norm_pos_iff.mpr hg
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (div_pos L.rad_pos hp).le,div_mul_cancel₀ _ hp.ne']

theorem gradient {i : σ} (hi : i ∈ L.nodes) : ‖h • L.g i‖ ≤ C := by
  by_cases hg : L.g i = 0
  · rw [hg,smul_zero,norm_zero]
    exact zero_le_one.trans L.large
  obtain ⟨z,hz⟩ := L.radius
  have hl := (L.range hi (hz (mem_closedBall_self L.rad_pos.le))).1
  have hu := (L.range hi (hz (L.ball_step _ hg z))).2
  simp only [val,linearEval,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hl hu
  have he : h/C / ‖L.g i‖ * ‖L.g i‖^2 = h/C * ‖L.g i‖ := by
    rw [sq,← mul_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hg)]
  rw [he,div_mul_eq_mul_div] at hu
  rw [norm_smul,Real.norm_of_nonneg L.positive.le]
  have hp := zero_lt_one.trans_le L.large
  exact (div_le_one hp).mp (by linarith)

def phi (i : σ) (x : Plane d) : Pair d := (L.val i x,h • L.g i)

theorem bound {i : σ} (hi : i ∈ L.nodes) {x : Plane d} (hx : x ∈ K.R.cell) :
    ‖L.phi i x‖ ≤ C := by
  have hr := L.range hi hx
  rw [phi,Prod.norm_def,Real.norm_of_nonneg hr.1]
  exact max_le (hr.2.trans L.large) (L.gradient hi)

#print axioms bound

end LinearCell

end NonLocalLib.Application.I6.Graded.Fifth
