module

public import NonLocalLib.Application.G8MinimumTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product estimates for the error in a cutoff approximation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

section
variable {F : Type*} [NormedAddCommGroup F]

theorem sq_plus (v w : F) : ‖v+w‖^2 ≤ 2*‖v‖^2 + 2*‖w‖^2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2).trans
    (by nlinarith [sq_nonneg (‖v‖ - ‖w‖)])

theorem sq_minus (v w : F) : ‖v-w‖^2 ≤ 2*‖v‖^2 + 2*‖w‖^2 := by
  simpa only [sub_eq_add_neg,norm_neg] using sq_plus v (-w)

variable [NormedSpace ℝ F]

theorem interpolate_sq (v w : F) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖v - t • w‖^2 ≤ 2*‖v‖^2 + 2*‖v-w‖^2 := by
  have h {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (v : F) : ‖q • v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_of_nonneg hq]
    exact mul_le_of_le_one_left (norm_nonneg _) hq'
  rw [show v - t • w = (1-t) • v + t • (v-w) by
    rw [sub_smul,one_smul,smul_sub,sub_add_sub_cancel]]
  apply (sq_plus _ _).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (h (sub_nonneg.mpr ht') (sub_le_self _ ht) v) 2) (by norm_num)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (h ht ht' (v-w)) 2) (by norm_num)

theorem jet_estimate (v w : ℝ) (P Q D : F) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖P - (t • Q + w • D)‖^2 ≤
    4 * (‖P‖^2 + ‖P-Q‖^2 + (v^2 + (v-w)^2)*‖D‖^2) := by
  rw [← sub_sub]
  apply (sq_minus _ _).trans
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have h : w^2 ≤ 2*v^2 + 2*(v-w)^2 := by nlinarith [sq_nonneg (2*v-w)]
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖D‖),interpolate_sq P Q ht ht']

end

end NonLocalLib.Application.G8.Balls.Variational
