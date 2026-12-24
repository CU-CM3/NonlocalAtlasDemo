module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I5 · What stronger response gains imply in a tracking problem

The abstract supplies neither numerical parameters nor the discrete
operators. This model uses an unconstrained square tracking objective
with a positive penalty on the squared source norm and diagonal
source-to-temperature response in an orthonormal basis.
-/

@[expose] public section

open Finset

noncomputable section

namespace NonLocalLib.Application.I5Bar

/-- Optimal source coefficient for gain d, target y and penalty α. -/
def source (α d y : ℝ) := d * y / (d ^ 2 + α)

def cost (α d y z : ℝ) := (d * z - y) ^ 2 + α * z ^ 2

theorem difference (α d y z : ℝ) (ha : 0 < α) :
    cost α d y z - cost α d y (source α d y) =
      (d ^ 2 + α) * (z - source α d y) ^ 2 := by
  unfold cost source
  field_simp
  ring

-- claim: I5-result-4@1
/-- Finite modal heat-source model for a bar. For arbitrary real gains,
including vanishing modes, recover the unique source minimizing the
regularized sum of squared temperature mismatches. The paper's bar
operator, data and admissible controls have not been reconstructed. -/
theorem heatSource {ι : Type*} [Fintype ι] (d y : ι → ℝ) (α : ℝ) (ha : 0 < α) :
    ∀ z : ι → ℝ, z ≠ (fun i => source α (d i) (y i)) →
      ∑ i, cost α (d i) (y i) (source α (d i) (y i)) < ∑ i, cost α (d i) (y i) (z i) := by
  intro z hz
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ source α (d j) (y j) := by
    by_contra! he
    exact hz (funext he)
  apply sum_lt_sum
  · intro i _
    rw [← sub_nonneg, difference _ _ _ _ ha]
    positivity
  · refine ⟨j, mem_univ j, ?_⟩
    rw [← sub_pos, difference _ _ _ _ ha]
    exact mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))

#print axioms heatSource

-- claim: I5-result-3@1
/-- A model comparison for one nonzero target mode shared by both
response operators. If the nonlocal gain b exceeds the nonnegative
local gain a, the optimized tracking mismatch strictly decreases.
The optimized source magnitude decreases exactly when α < a b.
The gain ordering and shared mode are extra assumptions. The abstract
does not provide enough information to test them in the examples. -/
theorem compare (a b α y : ℝ) (ha : 0 ≤ a) (hab : a < b) (hp : 0 < α)
    (hy : y ≠ 0) :
    |b * source α b y - y| < |a * source α a y - y| ∧
      (|source α b y| < |source α a y| ↔ α < a * b) := by
  have hb := ha.trans_lt hab
  have norm (d : ℝ) (hd : 0 ≤ d) : |source α d y| = d * |y| / (d ^ 2 + α) := by
    rw [source, abs_div, abs_mul, abs_of_nonneg hd, abs_of_pos (by positivity : 0 < d ^ 2 + α)]
  have err (d : ℝ) : |d * source α d y - y| = α * |y| / (d ^ 2 + α) := by
    have eq : d * source α d y - y = -(α * y / (d ^ 2 + α)) := by
      unfold source
      field_simp
      ring
    rw [eq, abs_neg, abs_div, abs_mul, abs_of_pos hp,
      abs_of_pos (by positivity : 0 < d ^ 2 + α)]
  have h := abs_pos.mpr hy
  rw [err, err, norm b hb.le, norm a ha]
  constructor
  · exact div_lt_div_of_pos_left (mul_pos hp h) (by positivity)
      (add_lt_add_left (by nlinarith : a ^ 2 < b ^ 2) _)
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    constructor
    · intro he
      by_contra! hn
      linarith only [he, mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) h.le) (sub_nonneg.mpr hn)]
    · intro he
      linarith only [mul_pos (mul_pos (sub_pos.mpr hab) h) (sub_pos.mpr he)]

#print axioms compare

end NonLocalLib.Application.I5Bar
