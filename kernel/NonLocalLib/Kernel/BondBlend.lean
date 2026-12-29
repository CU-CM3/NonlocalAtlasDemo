module
public import NonLocalLib.Kernel.StressLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite averages, squared bounds and a bounded discrepancy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
open Finset

def blend (m : ℕ) (v : ℕ → ℝ) := (∑ i ∈ range m, v i) / m

def clipped (r : ℝ) := min 1 |r|

theorem clipped_nonneg (r : ℝ) : 0 ≤ clipped r := le_min zero_le_one (abs_nonneg _)

theorem clipped_add (s t : ℝ) : clipped (s+t) ≤ clipped s + clipped t := by
  unfold clipped
  rcases le_total 1 |s| with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (clipped_nonneg _))
  rcases le_total 1 |t| with h'|h'
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (clipped_nonneg _))
  rw [min_eq_right h,min_eq_right h']
  exact (min_le_right _ _).trans (abs_add_le _ _)

theorem blend_square (hm : 0 < m) {v w : ℕ → ℝ}
    (h : ∀ i < m, (v i)^2 ≤ C * w i) :
    (blend m v)^2 ≤ C * blend m w := by
  have hM : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ := sq_sum_le_card_mul_sum_sq (s := range m) (f := v)
  have h₂ : (∑ i ∈ range m, (v i)^2) ≤ C * ∑ i ∈ range m, w i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => h i (mem_range.mp hi)
  rw [card_range] at h₁
  unfold blend
  rw [div_pow, ← mul_div_assoc]
  calc
    _ ≤ ((m:ℝ)*(C * ∑ i ∈ range m, w i))/(m:ℝ)^2 :=
      div_le_div_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left h₂ hM.le)) (sq_nonneg _)
    _ = _ := by field_simp

theorem blend_error (hm : 0 < m) {v w u : ℕ → ℝ}
    (h : ∀ i < m, |v i - C * w i| ≤ η*(1+u i)) :
    |blend m v - C * blend m w| ≤ η * (1+blend m u) := by
  have hM : (0:ℝ) < m := by exact_mod_cast hm
  unfold blend
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hM, mul_sum,← sum_sub_distrib]
  have hd := (abs_sum_le_sum_abs _ (range m)).trans
    (sum_le_sum (fun i hi => h i (mem_range.mp hi)))
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at hd
  exact (div_le_div_of_nonneg_right hd hM.le).trans_eq (by field_simp)

#print axioms clipped_nonneg
#print axioms clipped_add
#print axioms blend_square
#print axioms blend_error

end NonLocalLib.Kernel.BondPassage
