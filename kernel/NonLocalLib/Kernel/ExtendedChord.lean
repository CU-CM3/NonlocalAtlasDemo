module
public import NonLocalLib.Kernel.TranslatedCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sectional bound allowing infinite elastic work or infinitely many candidate jumps
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {U S : Set ℝ} {w f g : ℝ → ℝ} {a b : ℝ}

theorem SpecialLine.cost_at_origin (h : SpecialLine U S w f g)
    (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    griffith (slide t ⁻¹' U) a b (w ∘ slide t) ≤
      ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (f x ^ 2)) +
      ENNReal.ofReal b * Measure.count S := by
  by_cases hs : S.Finite
  · by_cases hx : (∫⁻ x, ENNReal.ofReal (f x ^ 2)) = ∞
    · rw [hx,ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne',top_add]
      exact le_top
    have hf : MemLp f 2 MeasureTheory.volume := by
      apply (memLp_two_iff_integrable_sq h.volume.aestronglyMeasurable).mpr
      exact ⟨(h.volume.aemeasurable.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr
          (lt_top_iff_ne_top.mpr hx)⟩
    exact h.translated_cost hs hf ha.le hb.le t
  rw [Measure.count_apply_infinite hs,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb).ne',add_top]
  exact le_top

#print axioms SpecialLine.cost_at_origin

end NonLocalLib.Kernel.Slicing
