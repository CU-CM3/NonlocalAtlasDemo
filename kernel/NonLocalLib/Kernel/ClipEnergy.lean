module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clipping and weighted difference quotients

For any nonnegative measurable weight on pairs, clipping a scaled
adjoint preserves membership in the corresponding energy class.
The inequality uses representatives only up to null sets.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace NonLocalLib.Kernel.Optimality

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {z p : X → ℝ} {α a b : ℝ}

def density (w : X × X → ℝ) (u : X → ℝ) (q : X × X) :=
  w q * (u q.1 - u q.2) ^ 2

theorem clip_pair (x y : ℝ) (hα : 0 < α) :
    (min b (max a (-x / α)) - min b (max a (-y / α))) ^ 2 ≤
      (x - y) ^ 2 / α ^ 2 := by
  have l (x y : ℝ) : |min b (max a x) - min b (max a y)| ≤ |x - y| := by
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    have h : |(0 : ℝ)| ≤ |x - y| := by rw [abs_zero]; exact abs_nonneg _
    exact max_le (by rw [sub_self]; exact h)
      ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by rw [sub_self]; exact h) le_rfl))
  have h := l (-x / α) (-y / α)
  rw [← sub_div, abs_div, abs_of_pos hα, neg_sub_neg, abs_sub_comm y] at h
  rw [← sq_abs, ← sq_abs (x - y), ← div_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem clip_integrable [SFinite μ] {w : X × X → ℝ} (hα : 0 < α)
    (proj : ∀ᵐ x ∂μ, z x = min b (max a (-p x / α))) (mz : Measurable z)
    (mw : Measurable w) (pos : ∀ q, 0 ≤ w q)
    (h : Integrable (density w p) (μ.prod μ)) :
    Integrable (density w z) (μ.prod μ) ∧
    (∫ q, density w z q ∂μ.prod μ) ≤ (∫ q, density w p q ∂μ.prod μ) / α ^ 2 := by
  have l : ∀ᵐ q ∂μ.prod μ, z q.1 = min b (max a (-p q.1 / α)) :=
    Measure.quasiMeasurePreserving_fst.ae proj
  have r : ∀ᵐ q ∂μ.prod μ, z q.2 = min b (max a (-p q.2 / α)) :=
    Measure.quasiMeasurePreserving_snd.ae proj
  have bound : ∀ᵐ q ∂μ.prod μ, density w z q ≤ density w p q / α ^ 2 := by
    filter_upwards [l, r] with q hl hr
    unfold density
    rw [hl, hr, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (clip_pair _ _ hα) (pos q)
  have g : Integrable (density w z) (μ.prod μ) := by
    refine (h.div_const (α ^ 2)).mono' ?_ ?_
    · unfold density
      exact (mw.mul (((mz.comp measurable_fst).sub (mz.comp measurable_snd)).pow_const
        (2 : ℕ))).aestronglyMeasurable
    filter_upwards [bound] with q hq
    rw [Real.norm_of_nonneg (show 0 ≤ density w z q from mul_nonneg (pos q) (sq_nonneg _))]
    exact hq
  refine ⟨g, ?_⟩
  rw [← integral_div]
  exact integral_mono_ae g (h.div_const _) bound

end NonLocalLib.Kernel.Optimality
