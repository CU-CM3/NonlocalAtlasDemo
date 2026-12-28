module

public import NonLocalLib.Application.I6FifthMass
public import NonLocalLib.Application.I6FifthRecover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense range for an arbitrary positive Lipschitz scalar coefficient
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

variable [CompleteSpace F]

theorem residual (ha : 1 ≤ A) {v : F} {x : Lp ℝ 2 (baseVol T)}
    (hx : D.poisson (x-G.mass • B.inc v) v) :
    ∃ g : Lp ℝ 2 (baseVol T),
      B.inc.adjoint (A • (x-G.mass • B.inc v) - g) = v ∧
      ‖g‖ ≤ (G.θ+G.slack)*‖x‖ := by
  let y := A • (x-G.mass • B.inc v)
  let r := (G.θ+G.slack)*‖x‖
  have hp : 0 ≤ r := mul_nonneg (add_nonneg G.nonneg G.slack_pos.le) (norm_nonneg _)
  have hb (w : F) : |⟪B.inc.adjoint y-v,w⟫| ≤ r*‖B.inc w‖ := by
    unfold y
    rw [inner_sub_left,B.inc.adjoint_inner_left,real_inner_smul_left]
    exact G.strict_test ha hx w
  obtain ⟨g,hg,hg'⟩ := recover_load B.inc (D.injective ha) _ hp hb
  refine ⟨g,?_,hg'⟩
  rw [map_sub,hg]
  exact sub_sub_cancel _ _

theorem approximate (ha : 1 ≤ A) {v : F} {x : Lp ℝ 2 (baseVol T)}
    (hx : D.poisson (x-G.mass • B.inc v) v) (hv : v ∈ D.strong) :
    ∃ y ∈ D.raised (A*G.mass), A^2*‖x-y‖^2 ≤ (G.θ+G.slack)^2 * ‖x‖^2 := by
  obtain ⟨g,hg,hg'⟩ := G.residual ha hx
  have hx' : A • x-g ∈ D.raised (A*G.mass) := by
    have he := D.raised_mem (m := A*G.mass) _ v hv hg
    rw [smul_sub,smul_smul,sub_right_comm,sub_add_cancel] at he
    exact he
  have hp := zero_lt_one.trans_le ha
  let y := A⁻¹ • (A • x-g)
  have hy : A • (x-y) = g := by
    unfold y
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hp.ne',one_smul,sub_sub_cancel]
  refine ⟨y,(D.raised _).smul_mem A⁻¹ hx',?_⟩
  have he : A^2*‖x-y‖^2 = ‖A • (x-y)‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [he,hy,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hg' 2

include G in
theorem dense (ha : 1 ≤ A) (hd : Dense (D.shifted : Set (Lp ℝ 2 (baseVol T)))) :
    Dense (D.loads : Set (Lp ℝ 2 (baseVol T))) := by
  have hp := zero_lt_one.trans_le ha
  have ht : G.θ + G.slack < A := by unfold slack; linarith only [G.strict]
  have hr : 0 < A^2 - (G.θ+G.slack)^2 :=
    sub_pos.mpr (pow_lt_pow_left₀ ht (add_nonneg G.nonneg G.slack_pos.le) (by decide))
  apply D.remove_shift (mul_pos hp (hp.trans_le G.mass_le))
  apply dense_transfer _ _ hr (sq_nonneg _) (D.larger ha G.mass_le hd)
  rw [sub_add_cancel]
  rintro x ⟨v,hv,hx⟩
  exact G.approximate ha hx hv

#print axioms dense

end Form.Gap

end NonLocalLib.Application.I6.Graded.Fifth
