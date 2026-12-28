module

public import NonLocalLib.Application.I6FifthForm
public import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth maxima with controlled value and derivative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {ε r : ℝ}

def rounded (ε a b : ℝ) := Real.sqrt ((a-b)^2 + ε^2)
def larger (ε a b : ℝ) := (a + b + rounded ε a b - ε) / 2
def tilt (ε a b : ℝ) := (a-b) / rounded ε a b

theorem rounded_pos (h : 0 < ε) (a b : ℝ) : 0 < rounded ε a b :=
  Real.sqrt_pos.mpr (by positivity)

theorem rounded_bounds (h : 0 < ε) (a b : ℝ) :
    ε ≤ rounded ε a b ∧ |a-b| ≤ rounded ε a b ∧ rounded ε a b ≤ |a-b| + ε := by
  refine ⟨Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (a-b)]),
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg ε]),?_⟩
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [sq_abs (a-b),mul_nonneg (abs_nonneg (a-b)) h.le]⟩

theorem tilt_bounds (h : 0 < ε) (a b : ℝ) :
    -1 ≤ tilt ε a b ∧ tilt ε a b ≤ 1 := by
  have hk := abs_le.mp (rounded_bounds h a b).2.1
  rw [tilt,le_div_iff₀ (rounded_pos h a b),div_le_iff₀ (rounded_pos h a b),neg_one_mul,one_mul]
  exact hk

theorem larger_bounds (h : 0 < ε) (a b : ℝ) :
    min a b ≤ larger ε a b ∧ larger ε a b ≤ max a b ∧ |larger ε a b - max a b| ≤ ε := by
  obtain ⟨hl,hd,hu⟩ := rounded_bounds h a b
  unfold larger
  rcases le_total a b with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at hd hu
    rw [min_eq_left he,max_eq_right he,abs_le]
    constructor
    · linarith
    refine ⟨by linarith,by linarith,by linarith⟩
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at hd hu
  rw [min_eq_right he,max_eq_left he,abs_le]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem larger_square (h : 0 < ε) (a b : ℝ) :
    ‖larger ε a b‖^2 ≤ ‖a‖^2 + ‖b‖^2 := by
  obtain ⟨hl,hu,_⟩ := larger_bounds h a b
  have ha : |a| ≤ max |a| |b| := le_max_left _ _
  have hb : |b| ≤ max |a| |b| := le_max_right _ _
  have he : |larger ε a b| ≤ max |a| |b| :=
    abs_le.mpr ⟨(le_min (abs_le.mp ha).1 (abs_le.mp hb).1).trans hl,
      hu.trans (max_le (abs_le.mp ha).2 (abs_le.mp hb).2)⟩
  simp only [Real.norm_eq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) he 2).trans
  rcases le_total |a| |b| with h₁|h₁
  · rw [max_eq_right h₁]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h₁]
  exact le_add_of_nonneg_right (sq_nonneg _)

def blend {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (r : ℝ) (u v : G) :=
  ((1+r)/2) • u + ((1-r)/2) • v

theorem blend_square {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : -1 ≤ r ∧ r ≤ 1) (u v : G) : ‖blend r u v‖^2 ≤ ‖u‖^2 + ‖v‖^2 := by
  have hp : 0 ≤ (1+r)/2 := by linarith [h.1]
  have hq : 0 ≤ (1-r)/2 := by linarith [h.2]
  have hb : ‖blend r u v‖ ≤ max ‖u‖ ‖v‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul_of_nonneg hp,norm_smul_of_nonneg hq]
    exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left ‖u‖ ‖v‖) hp)
      (mul_le_mul_of_nonneg_left (le_max_right ‖u‖ ‖v‖) hq)).trans_eq (by ring)
  apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
  rcases le_total ‖u‖ ‖v‖ with h₁|h₁
  · rw [max_eq_right h₁]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h₁]
  exact le_add_of_nonneg_right (sq_nonneg _)

#print axioms larger_square
#print axioms blend_square

end NonLocalLib.Application.I6.Graded.Fifth
