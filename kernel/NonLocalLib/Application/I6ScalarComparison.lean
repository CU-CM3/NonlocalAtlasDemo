module
public import NonLocalLib.Application.I6EntryDeviation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Comparison on the whole strong domain, including the reaction term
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
namespace Form.Entries

variable {D : Form T B A} (M : D.Entries) {c δ : ℝ}

theorem principal_error (hd : D.nearScalar c δ) (hδ : 0 ≤ δ)
    {v : F} {q : MatrixSpace T} (hq : (D.pair v,q) ∈ secondGraph T) (w : F) :
    |⟪D.act v,D.grad w⟫ - c * ⟪D.grad v,D.grad w⟫| ≤
      (d:ℝ)^2 * (δ*‖q‖ + M.l*‖D.grad v‖)*‖B.inc w‖ := by
  choose z hz using M.weighted_direction v
  rw [M.contract v z hz w,← diagonal_sum,← Finset.sum_sub_distrib,mul_assoc]
  simp_rw [← Finset.sum_sub_distrib]
  exact double_bound (fun i j => M.defect_bound hd hδ hq i j (z i j) (hz i j) w)

theorem load_error [CompleteSpace F] (ha : 1 ≤ A) (hd : D.nearScalar c δ) (hδ : 0 ≤ δ)
    {v : F} {q : MatrixSpace T} (hq : (D.pair v,q) ∈ secondGraph T)
    {x y : Lp ℝ 2 (baseVol T)} (hx : D.poisson x v) (hy : B.inc.adjoint y = v) :
    ‖y - c • x‖ ≤ (d:ℝ)^2 * (δ*‖q‖ + M.l*‖D.grad v‖) + A*‖B.inc v‖ := by
  let b := (d:ℝ)^2 * (δ*‖q‖ + M.l*‖D.grad v‖) + A*‖B.inc v‖
  have ha₀ := zero_lt_one.trans_le ha
  have hn : 0 ≤ b := by unfold b; positivity
  have he (w : F) : |⟪B.inc.adjoint (y-c • x),w⟫| ≤ b * ‖B.inc w‖ := by
    rw [B.inc.adjoint_inner_left,inner_sub_left,← B.inc.adjoint_inner_left,hy,
      real_inner_smul_left,hx w,M.mixed_form,add_sub_right_comm]
    unfold b
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (M.principal_error hd hδ hq w)
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (Gap.potential D v ha) (norm_nonneg _))))
  obtain ⟨z,hz,hz'⟩ := recover_load B.inc (D.injective ha) _ hn he
  rw [uniq_load B hz] at hz'
  exact hz'

#print axioms principal_error
#print axioms load_error

end Form.Entries

end NonLocalLib.Application.I6.Graded.Fifth
