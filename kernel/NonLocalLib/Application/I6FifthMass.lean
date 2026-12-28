module

public import NonLocalLib.Application.I6FifthFluxBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing a common shift for the Poisson comparison
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form.Gap
variable {D : Form T B A} (G : Gap D)

def slack := (A-G.θ)/2

def ratio := (G.k+A)/G.slack

def mass := A + G.ratio^2

theorem slack_pos : 0 < G.slack := half_pos (sub_pos.mpr G.strict)

theorem mass_le : A ≤ G.mass := le_add_of_nonneg_right (sq_nonneg _)

theorem ratio_pos : 0 < G.ratio :=
  div_pos (add_pos_of_nonneg_of_pos G.k.coe_nonneg (G.nonneg.trans_lt G.strict)) G.slack_pos

theorem ratio_slack : G.ratio*G.slack = G.k + A :=
  div_mul_cancel₀ _ G.slack_pos.ne'

variable {v : F} {x : Lp ℝ 2 (baseVol T)}

theorem costs (ha : 1 ≤ A) (hx : D.poisson (x-G.mass • B.inc v) v) :
    ‖x-G.mass • B.inc v‖ ≤ ‖x‖ ∧
      G.ratio * ‖D.grad v‖ ≤ ‖x‖ ∧ G.ratio * ‖B.inc v‖ ≤ ‖x‖ := by
  have hm := ha.trans G.mass_le
  have hp := zero_le_one.trans hm
  have he := D.lap_energy hx
  have hd : G.ratio^2 ≤ G.mass := le_add_of_nonneg_left (zero_le_one.trans ha)
  have h₁ := mul_le_mul_of_nonneg_right (hd.trans (show G.mass ≤ 2*G.mass by linarith))
    (sq_nonneg ‖D.grad v‖)
  have h₂ := mul_le_mul_of_nonneg_right (hd.trans (le_self_pow₀ hm (by decide : (2:ℕ) ≠ 0)))
    (sq_nonneg ‖B.inc v‖)
  have h₃ := mul_nonneg (by positivity : 0 ≤ 2*G.mass) (sq_nonneg ‖D.grad v‖)
  have h₄ := mul_nonneg (sq_nonneg G.mass) (sq_nonneg ‖B.inc v‖)
  have h₅ := sq_nonneg ‖x-G.mass • B.inc v‖
  refine ⟨le_of_sq_le_sq ?_ (norm_nonneg _),le_of_sq_le_sq ?_ (norm_nonneg _),
    le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  · linarith only [he,h₃,h₄]
  · rw [mul_pow]
    linarith only [he,h₁,h₄,h₅]
  rw [mul_pow]
  linarith only [he,h₂,h₃,h₅]

theorem strict_test (ha : 1 ≤ A) (hx : D.poisson (x-G.mass • B.inc v) v) (w : F) :
    |A * ⟪x-G.mass • B.inc v,B.inc w⟫ - ⟪v,w⟫| ≤
      ((G.θ+G.slack)*‖x‖) * ‖B.inc w‖ := by
  obtain ⟨h₀,h₁,h₂⟩ := G.costs ha hx
  apply (G.gap_bound ha hx w).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [add_mul,add_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left h₀ G.nonneg) ?_
  apply le_of_mul_le_mul_left _ G.ratio_pos
  rw [← mul_assoc G.ratio G.slack,G.ratio_slack,add_mul]
  linarith only [mul_le_mul_of_nonneg_left h₁ G.k.coe_nonneg,
    mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans ha)]

#print axioms strict_test

end Form.Gap

end NonLocalLib.Application.I6.Graded.Fifth
