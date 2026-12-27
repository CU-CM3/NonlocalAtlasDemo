module

public import NonLocalLib.Application.B7FlowGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Exponential changes of unknown on a finite time interval
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}

variable {m L M : ℝ} {J : V →L[ℝ] H} {A : Paths T V →L[ℝ] Paths T V}


def rate (L T : ℝ) := exp (|L| * |T|)

theorem rate_pos (L T : ℝ) : 0 < rate L T := exp_pos _

theorem weight_bound (L : ℝ) {t : ℝ} (ht : t ∈ Ioc 0 T) : exp (L*t) ≤ rate L T := by
  apply exp_le_exp.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_pos ht.1,abs_of_pos (ht.1.trans_le ht.2)]
  exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)

omit [CompleteSpace V] in
theorem weight_mem (L : ℝ) (u : Paths T V) :
    MemLp (fun t => exp (L*t) • u t) 2 (clock T) := by
  have hc : Continuous (fun t : ℝ => exp (L*t)) := by fun_prop
  refine (Lp.memLp u).of_le_mul (c := rate L T)
    (hc.stronglyMeasurable.smul (Lp.stronglyMeasurable u)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := T))] with t ht
  rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (weight_bound L ht) (norm_nonneg _)

def weight (L : ℝ) (u : Paths T V) := (weight_mem L u).toLp _

omit [CompleteSpace V] in
theorem weight_ae (L : ℝ) (u : Paths T V) : ∀ᵐ t ∂clock T, weight L u t = exp (L*t) • u t :=
  (weight_mem L u).coeFn_toLp

omit [CompleteSpace V] in
theorem weight_norm (L : ℝ) (u : Paths T V) : ‖weight L u‖ ≤ rate L T * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weight_ae L u,ae_restrict_mem measurableSet_Ioc] with t he ht
  rw [he,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (weight_bound L ht) (norm_nonneg _)

omit [CompleteSpace V] in
theorem weight_inverse (L : ℝ) (u : Paths T V) : weight L (weight (-L) u) = u := by
  apply Lp.ext
  filter_upwards [weight_ae L (weight (-L) u),weight_ae (-L) u] with t ht hu
  rw [ht,hu,smul_smul,← exp_add,neg_mul,add_neg_cancel,exp_zero,one_smul]

end NonLocalLib.Application.B7.Flow
