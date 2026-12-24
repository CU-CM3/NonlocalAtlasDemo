module

public import NonLocalLib.Kernel.Softening
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# P7 · Sensitivity of a displayed damage mask

Section 4.3, Figure 7. The node index uses bond-volume weights and the
peak stretch over the history at the observation time. The comparison
below uses two approximations on the same set of bonds.
-/

@[expose] public section

open Finset NonLocalLib.Kernel.Softening

noncomputable section

namespace NonLocalLib.Application.P7Mask

variable {ι : Type*}

def index (s : Thresholds) (B : Finset ι) (w p : ι → ℝ) :=
  1 - (∑ i ∈ B, w i * s.damage (p i)) / ∑ i ∈ B, w i

-- claim: P7-result-5@1
/-- Finite weighted model of the 0.4 damage threshold. With the 95–105
percent softening interval and a uniform error ε in the historical
peak stretches, the damage index changes by at most 10 ε / Sc. A
node farther than this from 0.4 keeps its classification. This does
not supply ε or verify branching in the simulated snapshots. -/
theorem mask (s : Thresholds) (B : Finset ι) (w p q : ι → ℝ) (Sc ε : ℝ)
    (hSc : 0 < Sc) (low : s.c = 0.95 * Sc) (high : s.d = 1.05 * Sc)
    (hw : ∀ i ∈ B, 0 ≤ w i) (mass : 0 < ∑ i ∈ B, w i)
    (err : ∀ i ∈ B, |p i - q i| ≤ ε) :
    |index s B w p - index s B w q| ≤ 10 * ε / Sc ∧
    (10 * ε / Sc < |index s B w p - 0.4| →
      (0.4 ≤ index s B w p ↔ 0.4 ≤ index s B w q)) := by
  have loss : s.loss = 10 / Sc := by
    rw [Thresholds.loss, high, low, show 1.05 * Sc - 0.95 * Sc = Sc / 10 by linarith]
    field_simp
  have h : |index s B w p - index s B w q| ≤ 10 * ε / Sc := by
    rw [index, index, sub_sub_sub_cancel_left, abs_sub_comm, ← sub_div, abs_div,
      abs_of_pos mass, div_le_iff₀ mass, ← sum_sub_distrib, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
    have h := s.damage_change (p i) (q i)
    rw [loss] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left (err i hi) (by positivity))
    rw [div_mul_eq_mul_div] at h'
    rw [mul_comm _ (w i)]
    exact mul_le_mul_of_nonneg_left h' (hw i hi)
  refine ⟨h, ?_⟩
  intro far
  rw [abs_le] at h
  rcases lt_abs.mp far with hp | hp <;> constructor <;> intro hg <;> linarith

#print axioms mask

end NonLocalLib.Application.P7Mask
