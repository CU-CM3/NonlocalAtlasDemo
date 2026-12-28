module

public import NonLocalLib.Application.I6FifthDense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer of dense range by a strict relative error estimate
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ}

theorem dense_transfer (S V : Submodule ℝ H) (ha : 0 < a) (hb : 0 ≤ b)
    (dense : Dense (V : Set H))
    (approx : ∀ x ∈ V, ∃ y ∈ S, (a+b)*‖x-y‖^2 ≤ b*‖x‖^2) :
    Dense (S : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro z hz
  have hh : IsClosed {x : H | (a+b)*(2*⟪x,z⟫-‖z‖^2) ≤ b*‖x‖^2} :=
    isClosed_le (continuous_const.mul
      ((continuous_const.mul (continuous_id.inner continuous_const)).sub continuous_const))
      (continuous_const.mul (continuous_id.norm.pow 2))
  have he : (a+b)*(2*⟪z,z⟫-‖z‖^2) ≤ b*‖z‖^2 := by
    apply closure_minimal _ hh (dense z)
    intro x hx
    obtain ⟨y,hy,hy'⟩ := approx x hx
    have h₀ := sq_nonneg ‖x-y-z‖
    rw [norm_sub_sq_real (x-y),inner_sub_left,hz y hy,sub_zero] at h₀
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [h₀])
      (add_nonneg ha.le hb)) hy'
  rw [real_inner_self_eq_norm_sq] at he
  by_contra h
  have hp := mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr h))
  linarith only [hp,he]

#print axioms dense_transfer

end NonLocalLib.Application.I6.Graded.Fifth
