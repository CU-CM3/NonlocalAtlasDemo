module

public import NonLocalLib.Application.C7InteriorCommutator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Integrable averages of second differences as test fields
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

variable {g : E → ℝ}


structure Weight (s : ℝ) (g : E → ℝ) : Prop where
  meas : Measurable g
  int : Integrable g
  nn : ∀ h, 0 ≤ g h
  upper : ∀ h, g h ≤ radial s h

def op (g : E → ℝ) (f : Fields E V) := ∫ h, (g h) • squareDiff h f

theorem sq_bound (h : E) (f : Fields E V) : ‖squareDiff h f‖ ≤ 4*‖f‖ := by
  rw [square_sum,norm_neg]
  exact (norm_add_le _ _).trans (by linarith [diff_bound h f,diff_bound (-h) f])

theorem sq_cont (f : Fields E V) : Continuous (fun h => squareDiff h f) := by
  simp_rw [square_sum]
  exact ((diff_cont f).add ((diff_cont f).comp continuous_neg)).neg

theorem Weight.int_op (G : Weight s g) (f : Fields E V) :
    Integrable (fun h => g h • squareDiff h f) := by
  refine (G.int.mul_const (4*‖f‖)).mono'
    (G.meas.stronglyMeasurable.smul (sq_cont f).stronglyMeasurable).aestronglyMeasurable ?_
  filter_upwards with h
  rw [norm_smul,Real.norm_of_nonneg (G.nn h)]
  exact mul_le_mul_of_nonneg_left (sq_bound _ _) (G.nn _)

theorem Weight.bound (G : Weight s g) (f : Fields E V) :
    ‖op g f‖ ≤ ((∫ h, g h) * 4) * ‖f‖ := by
  rw [mul_assoc,← integral_mul_const]
  apply norm_integral_le_of_norm_le (G.int.mul_const _)
  filter_upwards with h
  rw [norm_smul,Real.norm_of_nonneg (G.nn h)]
  exact mul_le_mul_of_nonneg_left (sq_bound _ _) (G.nn _)

variable [CompleteSpace V]

theorem Weight.pair (G : Weight s g) (f v : Fields E V) :
    ⟪f,op g v⟫ = ∫ h, g h * ⟪diff h f,diff h v⟫ := by
  rw [op,← integral_inner (G.int_op _)]
  apply integral_congr_ae
  filter_upwards with h
  rw [real_inner_smul_right,real_inner_comm,square_pair,real_inner_comm]

theorem Weight.pos_pair (G : Weight s g) (f : Fields E V) :
    ⟪f,op g f⟫ = ∫ h, g h * ‖diff h f‖^2 := by
  simp_rw [G.pair,real_inner_self_eq_norm_sq]

theorem Weight.diff_op (G : Weight s g) (z : E) (f : Fields E V) :
    diff z (op g f) = op g (diff z f) := by
  rw [op,op,← (diff (V := V) z).integral_comp_comm (G.int_op f)]
  apply integral_congr_ae
  filter_upwards with h
  simp only [map_smul,squareDiff,ContinuousLinearMap.comp_apply]
  rw [diff_comm z (-h),diff_comm z h]

theorem Weight.op_sq (G : Weight s g) (f : Fields E V) :
    ‖op g f‖^2 = ∫ h, g h * ⟪diff h f,op g (diff h f)⟫ := by
  rw [← real_inner_self_eq_norm_sq, G.pair]
  apply integral_congr_ae
  filter_upwards with h
  rw [G.diff_op,real_inner_comm]

theorem Weight.bond_op (G : Weight s g) (z : E) (u : Fields E E) :
    bond z (op g u) = op g (bond z u) := by
  rw [op,op,← (bond z).integral_comp_comm (G.int_op _)]
  apply integral_congr_ae
  filter_upwards with h
  simp only [map_smul,squareDiff,ContinuousLinearMap.comp_apply]
  rw [bond_diff,bond_diff]

end NonLocalLib.Application.C7.Interior
