module

public import NonLocalLib.Application.I6FifthTraceExact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A logarithmic height family for the untruncated state
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
open Mesh Coordinates Cylinder
variable {H E F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base H F} {s Y γ : ℝ} {M : ℕ}


def multiplier (d : ℕ) (c s b : ℝ) := 2*((1+s)/((d:ℝ)+1))/c + b

/-- A free nonnegative margin b is allowed in the logarithmic scale. -/
def calibrated (d : ℕ) (c s b n : ℝ) := 1 + multiplier d c s b * |Real.log n|

variable (d : ℕ) {c b n : ℝ} (hc : 0 < c) (hs : s ∈ Ioo (0:ℝ) 1) (hb : 0 ≤ b)

include hc hs hb in
theorem multiplier_pos : 0 < multiplier d c s b := by
  have hp := hs.1
  unfold multiplier
  positivity

include hc hs hb in
theorem at_least_one : 1 ≤ calibrated d c s b n :=
  le_add_of_nonneg_right (mul_nonneg (multiplier_pos d hc hs hb).le (abs_nonneg _))

include hc hs hb in
theorem chosen (n : ℝ) : Scale s (calibrated d c s b n) :=
  ⟨hs,zero_lt_one.trans_le (at_least_one d hc hs hb)⟩

theorem logarithmic (hn : 1 ≤ |Real.log n|) :
    multiplier d c s b * |Real.log n| ≤ calibrated d c s b n ∧
    calibrated d c s b n ≤ (1+multiplier d c s b) * |Real.log n| := by
  unfold calibrated
  rw [add_mul,one_mul]
  exact ⟨le_add_of_nonneg_left zero_le_one,add_le_add_left hn _⟩

include hc hs hb in
theorem sufficient :
    (1+s)/((d:ℝ)+1) * Real.log n ≤ c * calibrated d c s b n / 2 := by
  let w := (1+s)/((d:ℝ)+1)
  have hs' := hs.1
  have h : 0 ≤ w := by unfold w; positivity
  have he : c * calibrated d c s b n / 2 =
      c/2 + w*|Real.log n| + c*b*|Real.log n|/2 := by
    unfold calibrated multiplier w
    field_simp
    ring
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) h)
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))

#print axioms sufficient

end NonLocalLib.Application.I6.Graded.Fifth
