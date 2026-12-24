module

public import NonLocalLib.Application.C2CompleteRadial
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# C2 · The first moment in the radial component identity

Du, Gunzburger, Lehoucq and Zhou, 7 September 2011, PDF
pp. 26–27. We use the integrability assumption on the signed
first moment explicitly in the addition of reflected integrals.
The sign formula for the two weighted rows is valid more
generally, as proved separately in component_sign.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Radial
open MeasureTheory NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction
open NonLocalLib.Application.C2

variable {n : ℕ}

theorem first_moment {ε : ℝ} {φ : ℝ → ℝ} {j : Fin n}
    (hj : IntegrableOn (fun z : R n => z j * φ ‖z‖) (Metric.ball 0 ε)) :
    (∫ z in Metric.ball (0 : R n) ε, z j * φ ‖z‖) = 0 := by
  let f := (Metric.ball (0 : R n) ε).indicator (fun z => z j * φ ‖z‖)
  have hi : Integrable f := hj.integrable_indicator measurableSet_ball
  have hr : Integrable (fun z => f (-z)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hi
  have h : ∀ z : R n, f z + f (-z) = 0 := by
    intro z
    simp only [f, Set.indicator, Metric.mem_ball, dist_zero_right, norm_neg]
    split <;> simp
  rw [← integral_indicator measurableSet_ball]
  change (∫ z, f z) = 0
  apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  rw [two_mul, mul_zero]
  calc
    _ = (∫ z, f z) + (∫ z, f (-z)) := by rw [integral_neg_eq_self f volume]
    _ = 0 := by rw [← integral_add hi hr]; simp only [h, integral_zero]

-- claim: C2-L5.1@1
/-- Lemma 5.1, (5.10a–b) and (5.11). The two weighted
components equal the displayed ball integrals with opposite
signs. The radial first moment on that ball vanishes. All
three integrals are assumed to exist in the ordinary sense. -/
theorem component_and_cancellation (ε : ℝ) (φ : ℝ → ℝ) (u : R n → ℝ) (x : R n)
    (H : Rows (G n) (D n) (radial ε φ) u x) (j : Fin n)
    (hj : IntegrableOn (fun z : R n => z j * φ ‖z‖) (Metric.ball 0 ε)) :
    (∫ z in Metric.ball (0 : R n) ε, z j * φ ‖z‖) = 0 ∧
    (G n).weighted volume (radial ε φ) u x j =
      (∫ z in Metric.ball (0 : R n) ε, (u (x+z)+u x)*z j*φ ‖z‖) ∧
    (D n).weightedDual volume (radial ε φ) u x j =
      -(∫ z in Metric.ball (0 : R n) ε, (u (x+z)-u x)*z j*φ ‖z‖) ∧
    (G n).weighted volume (radial ε φ) u x j =
      -((D n).weightedDual volume (radial ε φ) u x j) :=
  ⟨first_moment hj, component_sign ε φ u x H j⟩

#print axioms component_and_cancellation

end NonLocalLib.Application.C2Complete.Radial
