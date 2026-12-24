module

public import NonLocalLib.Application.P7
public import NonLocalLib.Kernel.ACGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# P7 · Sign of the dissipative contribution

The time derivative is used almost everywhere, so transitions in the
history maximum need not be differentiable at every time.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P7Energy

open Set MeasureTheory NonLocalLib.Kernel.Softening

/-- The history is held at its initial value at negative times. -/
def peak (S : ℝ → ℝ) (t : ℝ) := sSup (S '' Icc 0 (max 0 t))

theorem history {S : ℝ → ℝ} (hs : Continuous S) : Monotone (peak S) := by
  intro t u h
  apply csSup_le_csSup
  · exact isCompact_Icc.bddAbove_image hs.continuousOn
  · exact (nonempty_Icc.mpr (le_max_left _ _)).image _
  · exact image_mono (Icc_subset_Icc_right (max_le_max le_rfl h))

theorem loss (q : Thresholds) {S : ℝ → ℝ} (hs : Continuous S) :
    Antitone (fun t => q.damage (peak S t)) := by
  intro t u h
  unfold Thresholds.damage ramp clip
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (max_le_max le_rfl (min_le_min (history hs h) le_rfl)) le_rfl)
    (sub_nonneg.mpr q.failure.le))

theorem signForce (q : Thresholds) (x : ℝ) :
    (0 ≤ x → 0 ≤ q.force x) ∧ (x ≤ 0 → q.force x ≤ 0) := by
  have h₁ := q.compression
  have h₂ := q.negative
  have h₃ := q.tension
  have h₄ := q.failure
  rw [q.force_eq]
  split
  · simp
  next ha =>
    split
    next hb =>
      refine ⟨by intro hx; linarith, fun _ => ?_⟩
      exact mul_nonpos_of_nonpos_of_nonneg h₂.le
        (div_nonneg (sub_nonneg.mpr (le_of_not_ge ha)) (sub_nonneg.mpr h₁.le))
    next hb =>
      split
      · exact ⟨id,id⟩
      next hc =>
        split
        next hd =>
          refine ⟨fun _ => ?_, by intro hx; linarith⟩
          exact mul_nonneg h₃ (div_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr h₄.le))
        · simp

theorem stored (q : Thresholds) (x : ℝ) :
    0 ≤ ∫ r in (0 : ℝ)..x, q.force r := by
  rcases le_total 0 x with h | h
  · exact intervalIntegral.integral_nonneg h (fun r hr => (signForce q r).1 hr.1)
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le h]
    apply neg_nonneg.mpr
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (signForce q r).2 hr.2

-- claim: P7-result-4@1
/-- Theorem 4. For continuous bond stretches the running maximum
makes the specified damage factor nonincreasing. Using the primitive
of the printed force, derive energy decay for an absolutely continuous
total energy satisfying the reduced power identity a.e. Here w absorbs
the half factor, length and kernel in (14). The cancellation from the
equation of motion and the regularity of the total energy remain inputs. -/
theorem dissipation {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : X → ℝ → ℝ) (w : X → ℝ) (q : Thresholds)
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ x, Continuous (S x))
    {E : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (he : AbsolutelyContinuousOnInterval E 0 T)
    (hp : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) T), deriv E t =
      ∫ x, w x * (∫ r in (0 : ℝ)..S x t, q.force r) *
        deriv (fun s => q.damage (peak (S x) s)) t ∂μ) :
    AntitoneOn E (Icc (0 : ℝ) T) := by
  intro a ha b hb hab
  have sub : Ioc a b ⊆ Ioc 0 T := Ioc_subset_Ioc ha.1 hb.2
  have hi := (he.mono (show uIcc a b ⊆ uIcc 0 T by
    rw [uIcc_of_le hab, uIcc_of_le hT]
    exact Icc_subset_Icc ha.1 hb.2)).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab] at hi
  apply sub_nonpos.mp
  rw [← hi]
  apply integral_nonpos_of_ae
  filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) hp] with t ht
  rw [ht]
  exact integral_nonpos fun x => mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (hw x) (stored q _)) (loss q (hs x)).deriv_nonpos
#print axioms dissipation

end NonLocalLib.Application.P7Energy
