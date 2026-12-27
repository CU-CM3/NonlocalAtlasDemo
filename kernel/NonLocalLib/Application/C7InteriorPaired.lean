module

public import NonLocalLib.Application.C7InteriorMultiply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Pair opposite jumps before estimating the cutoff error
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C7Weighted C7Tripods C7Tails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open C7Fubini

variable {s r a b : ℝ} {k : E → ℝ} {u v : Fields E E} {Ω Λ : Set E}

variable {η : E → ℝ} {A : ℝ}


def squareDiff (z : E) : Fields E V →L[ℝ] Fields E V :=
  (diff (-z)).comp (diff z)

theorem square_pair (z : E) (f g : Fields E V) :
    ⟪squareDiff z f,g⟫ = ⟪diff z f,diff z g⟫ := by
  rw [squareDiff,ContinuousLinearMap.comp_apply,dual_diff,neg_neg]

theorem square_sum (z : E) (f : Fields E V) :
    squareDiff z f = -(diff z f + diff (-z) f) := by
  simp only [squareDiff,ContinuousLinearMap.comp_apply,diff_apply,map_sub,tr_tr,neg_add_cancel,tr_zero]
  abel

theorem diff_neg_norm (z : E) (f : Fields E V) : ‖diff (-z) f‖ = ‖diff z f‖ := by
  rw [← (tr z).norm_map (diff (-z) f),diff_apply,map_sub,tr_tr,add_neg_cancel,tr_zero,
    diff_apply,norm_sub_rev]

theorem Cut.second_bound (h : Cut η A) (z : E) (f : Fields E V) :
    ‖h.offset z f + h.offset (-z) f‖ ≤ A * scale z^2 * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_add (h.offset z f) (h.offset (-z) f),h.offset_ae z f,
    h.offset_ae (-z) f] with x ha hb hc
  rw [ha,Pi.add_apply,hb,hc,← add_smul,norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h.second _ _) (norm_nonneg _)

theorem Cut.paired (h : Cut η A) (z : E) (f : Fields E V) :
    squareDiff z (h.mul f) - h.mul (squareDiff z f) =
      -((h.offset z (diff z f) + h.offset (-z) (diff (-z) f)) +
        (h.offset z f + h.offset (-z) f)) := by
  have ho (t : E) : h.offset t (tr t f) = h.offset t (diff t f) + h.offset t f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (h.offset t (diff t f)) (h.offset t f),
      h.offset_ae t (tr t f),h.offset_ae t (diff t f),h.offset_ae t f,
      diff_ae t f,tr_ae t f] with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁,Pi.add_apply,h₂,h₃,h₄,h₅,h₆,← smul_add,sub_add_cancel]
  have hm : h.mul (squareDiff z f) = -(h.mul (diff z f)+h.mul (diff (-z) f)) := by
    rw [square_sum]
    apply Lp.ext
    filter_upwards [h.mul_ae (-(diff z f + diff (-z) f)),
      Lp.coeFn_neg (diff z f+diff (-z) f),Lp.coeFn_add (diff z f) (diff (-z) f),
      Lp.coeFn_neg (h.mul (diff z f)+h.mul (diff (-z) f)),
      Lp.coeFn_add (h.mul (diff z f)) (h.mul (diff (-z) f)),h.mul_ae (diff z f),
      h.mul_ae (diff (-z) f)] with x ha hb hc hd he hf hg
    rw [ha,hb,Pi.neg_apply,hc,Pi.add_apply,hd,Pi.neg_apply,he,Pi.add_apply,hf,hg,smul_neg,smul_add]
  rw [hm,square_sum,h.product,h.product,ho,ho]
  abel

theorem Cut.paired_bound (h : Cut η A) (z : E) (f : Fields E V) :
    ‖squareDiff z (h.mul f) - h.mul (squareDiff z f)‖ ≤
      2 * (A * scale z * ‖diff z f‖) + A * scale z^2 * ‖f‖ := by
  rw [h.paired,norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h.second_bound _ _))
  refine (norm_add_le _ _).trans ((add_le_add (h.offset_bound _ _) (h.offset_bound _ _)).trans_eq ?_)
  rw [diff_neg_norm,show scale (-z) = scale z by simp [scale],two_mul]

theorem Cut.bond_error (h : Cut η A) (z : E) (u v : Fields E E) :
    |⟪bond z (h.mul u),bond z v⟫ - ⟪bond z u,bond z (h.mul v)⟫| ≤
      (2 * (A * scale z * ‖bond z u‖) + A * scale z^2 * ‖u‖) * ‖v‖ := by
  rw [bond_apply,bond_apply,bond_apply,bond_apply,h.mul_ax,h.mul_ax,← square_pair,← square_pair,
    ← h.mul_symmetric,← inner_sub_left]
  have ha := h.pos
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ (ax_le _ _) (norm_nonneg _) ?_)
  · exact (h.paired_bound _ _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (ax_le _ _) (by positivity)))
  · have := scale_nn z
    positivity

#print axioms Cut.bond_error

end NonLocalLib.Application.C7.Interior
