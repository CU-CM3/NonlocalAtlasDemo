module

public import NonLocalLib.Application.H3FifthIteration

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Pointwise matrix bound for every nonempty difference of mesh indices
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Spatial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℕ → E ≃L[ℝ] E} {n m k L M : ℕ} {C : ℝ}


def cell (n : ℕ) (t : ℝ) := ⌊(n:ℝ)*t⌋₊

theorem cell_mono (n : ℕ) (h : s ≤ t) : cell n s ≤ cell n t :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

theorem small_block (d n : ℕ) (hd : 0 < d) (hn : 2*d ≤ n)
    (hs : 0 ≤ s) (hst : s ≤ t) (h : t-s ≤ 1/(2*d:ℝ)) :
    d*(cell n t - cell n s) ≤ n := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn' : 2*(d:ℝ) ≤ n := by exact_mod_cast hn
  have ha : ((cell n t-cell n s:ℕ):ℝ) ≤ n*(t-s)+1 := by
    rw [Nat.cast_sub (cell_mono n hst)]
    unfold cell
    linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hs.trans hst)),
      Nat.lt_floor_add_one ((n:ℝ)*s)]
  have hb := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
  have hc := mul_le_mul_of_nonneg_left
    (ha.trans (add_le_add hb (le_refl (1:ℝ)))) hd'.le
  have he : (d:ℝ) * (n * (1/(2*d:ℝ))+1) = n/2+d := by field_simp
  rw [he] at hc
  exact_mod_cast hc.trans (by linarith : (n:ℝ)/2 + d ≤ n)

theorem Regular.grid {K : ℝ → E →L[ℝ] E} (h : Regular B K) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t-s ≤ δ →
      cell n s < cell n t → ‖ratio B n (cell n t-cell n s)‖ < ε := by
  obtain ⟨d,hd,hb⟩ := h.small he
  refine ⟨1/(2*d:ℝ),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*d)] with n hn
  intro s t hs hst ht hdiff
  exact hb n _ (Nat.sub_pos_of_lt hdiff) (small_block d n hd hn hs hst ht)

#print axioms Regular.grid

end Spatial

end NonLocalLib.Application.H3Fifth
