module

public import NonLocalLib.Application.H3FifthNormalizeRatio

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Comparison of real and integer observation meshes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Function
namespace LimitWalk
open Spatial Renewal Payoff
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {Y : ℕ → Ω → E} {K : ℝ → E →L[ℝ] E}
    {V : W → E} {A : W → ℝ → E} {η : ℝ≥0∞} {q : ℝ → ℝ}

def ratioTime (r t : ℝ) := r/(⌊r⌋₊:ℝ)*max t 0

theorem ratio_small (hr : 1 ≤ r) : 0 < (⌊r⌋₊:ℝ) ∧ r/(⌊r⌋₊:ℝ) ≤ 2 := by
  have hx : 1 ≤ (⌊r⌋₊:ℝ) := by exact_mod_cast Nat.le_floor (show ((1:ℕ):ℝ) ≤ r by simpa using hr)
  have hp := zero_lt_one.trans_le hx
  exact ⟨hp,(div_le_iff₀ hp).mpr (by linarith [Nat.lt_floor_add_one r])⟩

theorem ratio_nonnegative (hr : 1 ≤ r) (t : ℝ) : 0 ≤ ratioTime r t :=
  mul_nonneg (div_nonneg (zero_le_one.trans hr) (Nat.cast_nonneg _)) (le_max_right _ _)

theorem ratio_distance (hr : 1 ≤ r) (s t : ℝ) :
    |ratioTime r s - ratioTime r t| ≤ 2 * |s-t| := by
  rw [ratioTime,ratioTime,← mul_sub,abs_mul,
    abs_of_nonneg (div_nonneg (zero_le_one.trans hr) (Nat.cast_nonneg _))]
  have hh := abs_max_sub_max_le_max s 0 t 0
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg (s-t))] at hh
  exact mul_le_mul (ratio_small hr).2 hh (abs_nonneg _) zero_le_two

def scaled (B : ℝ → E ≃L[ℝ] E) (Y : ℕ → Ω → E) (r : ℝ) (ω : Ω) (t : ℝ) :=
  B r (walk Y ⌊r*max t 0⌋₊ ω)

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem adjust_scaled (hr : 1 ≤ r) (B : ℝ → E ≃L[ℝ] E) (Y : ℕ → Ω → E) (ω : Ω) (t : ℝ) :
    scaled B Y r ω t = adjustment B r
      (spatial (integer B) Y ⌊r⌋₊ (ratioTime r t) ω) := by
  unfold scaled spatial cell ratioTime
  rw [adjustment_action,← mul_assoc,mul_div_cancel₀ _ (ratio_small hr).1.ne']

#print axioms adjust_scaled

end LimitWalk

end NonLocalLib.Application.H3Fifth
