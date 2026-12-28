module

public import NonLocalLib.Application.H7FifthScalar

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · An independent evaluation of the full contour for a constant trajectory
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue (b)
variable {j k m n : ℕ}
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application
open NonLocalLib.Application.H9Continue
variable {K d θ δ R : ℝ} {q : ℂ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : E →ₗ[ℂ] E} {g x₀ : E} {Y : ℕ → E} {smooth : Bool}

def refining (t : ℝ) (j : ℕ) := t / ((j:ℝ)+1)

theorem refining_pos (ht : 0 < t) (j : ℕ) : 0 < refining t j := by
  unfold refining
  positivity

theorem refining_limit (t : ℝ) : Tendsto (refining t) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
  unfold refining
  simpa only [← mul_div_assoc,mul_one,mul_zero] using h

theorem refining_equal (j : ℕ) (t : ℝ) : ((j+1:ℕ):ℝ) * refining t j = t := by
  rw [refining,Nat.cast_succ]
  field_simp

theorem refining_sector (A : Narrow K d θ) (ht : 0 < t) (j : ℕ) :
    Sector (refining t j) t⁻¹ (cutoffRadius (refining t j) θ) θ := by
  apply cutoff_sector (refining_pos ht j) (inv_pos.mpr ht) _ A.angle A.limit
  rw [← div_eq_mul_inv]
  apply le_trans _ (show (1:ℝ) ≤ π by linarith [pi_gt_three])
  apply (div_le_one ht).mpr
  exact div_le_self ht.le (by simp)

-- claim: H7-t4-1@1
/-- Normalization follows by exact finite inversion at zero operator and passage
to the limit along the physical time grids. No continuous inversion identity is used. -/
theorem full_unit [CompleteSpace E] (A : Narrow K d θ) (ht : 0 < t) (v : E) :
    fullContour t t⁻¹ θ (constantSymbol v) = v := by
  obtain ⟨D,hD,clk⟩ := clock_bound
  let C := H9Continue.contourCost θ 1 (timeCost K (budget D)*‖v‖)
  have hh := ((refining_limit t).const_mul C).mul_const (t^(-(1:ℝ)))
  rw [mul_zero,zero_mul] at hh
  have hc : ‖v - fullContour t t⁻¹ θ (constantSymbol v)‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hh
    intro j
    exact zero_control A (refining_sector A ht j) hD clk
      (α := 1/2) (by norm_num) (by norm_num) (Nat.succ_pos _) (refining_equal j t) v
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hc)).symm

#print axioms full_unit

end NonLocalLib.Application.H7.Fifth
