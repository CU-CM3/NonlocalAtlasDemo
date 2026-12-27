module

public import NonLocalLib.Application.N16GainDyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Directional lower bound for the translation energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}


theorem wave_shift (a t : ℝ) (k N : ℕ) :
    factor a ^ k * (delta (t/(2:ℝ)^k)).re ≤ (wave a (N+k) t).re := by
  induction k generalizing t with
  | zero =>
    rw [pow_zero,pow_zero,div_one,one_mul,Nat.add_zero]
    cases N with
    | zero => exact le_rfl
    | succ N =>
      rw [re_succ]
      exact le_add_of_nonneg_right (mul_nonneg (factor_pos _).le (re_nn _ _ _))
  | succ k ih =>
    rw [← Nat.add_assoc N k 1,re_succ]
    refine le_trans ?_ (le_add_of_nonneg_left (delta_nn _))
    rw [pow_succ',pow_succ',mul_assoc,← div_div]
    exact mul_le_mul_of_nonneg_left (ih (t/2)) (factor_pos _).le

theorem wave_detect (ha : 0 < a) (t : ℝ) :
    ∃ k : ℕ, ∀ n ≥ k, |t|^a ≤ 1 + (wave a n t).re := by
  by_cases ht : 1 ≤ 4*|t|
  · obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ht (by norm_num : (1:ℝ) < 2)
    rw [pow_succ] at hk'
    have hp : 0 < (2:ℝ)^k := by positivity
    have h1 : 1/4 ≤ |t/(2:ℝ)^k| := by
      rw [abs_div,abs_of_pos hp,le_div_iff₀ hp]
      linarith
    have h2 : |t/(2:ℝ)^k| ≤ 1/2 := by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
      linarith
    refine ⟨k,?_⟩
    intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm k m]
    have hl : |t|^a ≤ factor a ^ k := by
      rw [factor,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm a,
        rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact rpow_le_rpow (abs_nonneg _) (by linarith) ha.le
    exact (hl.trans (le_mul_of_one_le_right (pow_nonneg (factor_pos _).le k)
      (delta_lower h1 h2))).trans ((wave_shift a t k m).trans (le_add_of_nonneg_left zero_le_one))
  exact ⟨0,fun n _ => (rpow_le_one (abs_nonneg _) (by linarith) ha.le).trans
    (le_add_of_nonneg_right (re_nn _ _ _))⟩

end NonLocalLib.Application.N16.Gain
