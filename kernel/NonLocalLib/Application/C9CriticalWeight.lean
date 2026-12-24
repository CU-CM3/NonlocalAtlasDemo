module

public import NonLocalLib.Application.C10LevelBound
public import NonLocalLib.Application.C9RoundTwoEstimates
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# C9 · The critical kernel on the unit interaction ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Critical
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

open NonLocalLib.Kernel.Translation Metric Real
open NonLocalLib.Application.C10.Inversion
variable {n : ℕ} {s p q : ℝ}
local notation "E" => Space n


def K {n : ℕ} (s : ℝ) (z : Space n) :=
  if ‖z‖ ≤ 1 then ‖z‖^(s-n) else 0

theorem K_pos (s : ℝ) (z : E) : 0 ≤ K s z := by
  unfold K
  split <;> positivity

theorem K_meas (n : ℕ) (s : ℝ) : Measurable (K (n:=n) s) := by
  unfold K
  apply Measurable.ite (measurableSet_le measurable_norm measurable_const) _ measurable_const
  fun_prop

theorem K_neg (s : ℝ) (z : E) : K s (-z) = K s z := by simp only [K,norm_neg]

variable [NeZero n]

theorem K_row (hs : 0 < s) (hn : s < n) (x : E) :
    Integrable (fun y : E => K s (x-y)) ∧
    (∫ y : E, K s (x-y)) ≤ area n * (1/s + 1) := by
  obtain ⟨i,e⟩ := cutWeightIntegral (n:=n) (b:=1) (s:=s+1) zero_lt_one
    (by linarith) zero_lt_one
  have bound (z : E) : ‖K s z‖ ≤ cutWeight n (s+1) 1 1 ‖z‖ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (K_pos _ _)]
    by_cases a : ‖z‖ ≤ 1
    · simp only [K,cutWeight,ite_eq_left a,one_mul]
      by_cases b : ‖z‖ = 0
      · rw [b,Real.zero_rpow (by positivity : s+1 ≠ 0),zero_mul,
          Real.zero_rpow (by
            linarith : s-n ≠ 0)]
      rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg z) (Ne.symm b))]
      exact le_of_eq (by congr 1; ring)
    simp only [K,cutWeight,ite_eq_right a]
    positivity
  have j := i.mono' (K_meas n s).aestronglyMeasurable (ae_of_all _ bound)
  refine ⟨j.comp_sub_left x,?_⟩
  rw [integral_sub_left_eq_self _ volume x]
  refine (integral_mono j i (fun z => (le_abs_self _).trans (bound z))).trans_eq ?_
  simpa [sub_eq_add_neg] using e

end NonLocalLib.Application.C9.Critical
