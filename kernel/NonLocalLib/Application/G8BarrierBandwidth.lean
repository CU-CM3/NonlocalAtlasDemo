module

public import NonLocalLib.Application.G8BarrierResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canceling the empirical degree and bandwidth powers in the remainder
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → E} {η : ℝ → ℝ} {γ f : E → ℝ} {d n : ℕ} {x y : E}
    {r b A M : ℝ}

variable {p q : E → ℝ}

variable {Γ : Set E} {α a : ℝ}

omit [NormedSpace ℝ E] in
theorem count_real (hs : sparse z n d r A) (ha : 0 < A) (hr : 0 < r)
    {i : ℕ} (hi : i < n) :
    hits z n (closedBall (z i) (2*r)) ≤ n * ((1+level A d)*r^d) := by
  have hb : 0 < 1 + level A d := by unfold level; positivity
  have hc := hs i hi
  rw [as_count] at hc
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hb.le,
    ENNReal.ofReal_natCast,ENNReal.ofReal_pow hr.le]
  exact hc

theorem test_error (hs : sparse z n d r A) (hA : 0 < A)
    (hη : Profile η) (hr : 0 < r) (ha : 0 < a) (hα : 0 ≤ α)
    {i : ℕ} (hi : i < n) (hx : 2*r < infDist (z i) Γ) (hjet : Jet (z i) f p q r b) :
    |op z n d η r (singular Γ a α) f (z i) -
      expansion z n d η r (singular Γ a α) p q (z i)| ≤
      8 * (1 + level A d) * η 0 * b * r * envelope Γ a α r (z i) := by
  have he := (profile_range hη (show (0:ℝ) ≤ 0 by exact le_rfl)).1
  have hb := hjet.nonneg
  have hp : 0 < infDist (z i) Γ - 2*r := sub_pos.mpr hx
  have hm : 0 ≤ envelope Γ a α r (z i) := by unfold envelope; positivity
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  apply (sum_error hjet hη hr hx ha hα).trans
  apply le_trans (mul_le_mul_of_nonneg_right (count_real hs hA hr hi) (by positivity))
  rw [pow_add]
  exact le_of_eq (by field_simp; ring)

#print axioms test_error

end NonLocalLib.Application.G8.Barrier
