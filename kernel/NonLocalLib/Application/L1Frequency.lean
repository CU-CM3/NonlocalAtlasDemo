module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# L1 · Fourier sensitivity and layer averaging

Models for the frequency experiments in arXiv:2005.10076v1, Sections
5 and 6. Neither model optimizes a kernel or reproduces a loss curve.
-/

@[expose] public section

open Real MeasureTheory

noncomputable section

namespace NonLocalLib.Application.L1Frequency

-- claim: L1-result-4@1
/-- Frequency model for the sinusoidal training data (5.5). For the
cosine multiplier of an even interaction, a perturbation D of the
kernel contributes at most k²/2 times its absolute second moment.
This gives a bound on sensitivity near the origin at low frequency,
without explaining a specific degree cutoff or predicting validation
loss. The Fourier representation is an input to the model. -/
theorem multiplier (μ : Measure ℝ) (D : ℝ → ℝ) (k : ℝ)
    (moment : Integrable (fun z => |D z| * z ^ 2) μ)
    (meas : Measurable D) :
    Integrable (fun z => D z * (1 - cos (k * z))) μ ∧
    |∫ z, D z * (1 - cos (k * z)) ∂μ| ≤ k ^ 2 / 2 * ∫ z, |D z| * z ^ 2 ∂μ := by
  have h : ∀ᵐ z ∂μ, ‖D z * (1 - cos (k * z))‖ ≤ k ^ 2 / 2 * (|D z| * z ^ 2) := by
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
    have hc : 1 - cos (k * z) ≤ (k * z) ^ 2 / 2 :=
      by linarith only [one_sub_sq_div_two_le_cos (x := k * z)]
    linarith only [mul_le_mul_of_nonneg_left hc (abs_nonneg (D z))]
  have m : Measurable (fun z : ℝ => D z * (1 - cos (k * z))) :=
    meas.mul (measurable_const.sub ((continuous_cos.comp
      (continuous_const.mul continuous_id)).measurable))
  refine ⟨(moment.const_mul _).mono' m.aestronglyMeasurable h, ?_⟩
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (moment.const_mul _) h

#print axioms multiplier

/-- Mean of the force on a cell centered at x with half-width L. -/
def average (k L x : ℝ) := (∫ y in x-L..x+L, sin (k * y)) / (2 * L)

theorem average_eq (k L x : ℝ) (hk : 0 < k) (hL : 0 < L) :
    average k L x = sin (k * x) * (sin (k * L) / (k * L)) := by
  rw [average, intervalIntegral.integral_comp_mul_left sin hk.ne', integral_sin,
    smul_eq_mul, mul_sub k x L, mul_add k x L, cos_sub, cos_add]
  field_simp
  ring

-- claim: L1-result-5@1
/-- For the two Figure 7 forcings, the actual period-cell averaging
with L = 0.1 retains more than 97% of the low-frequency amplitude and
at most 25% of the high-frequency amplitude. This quantifies source
averaging alone. The learned solution, its microstructure error, and
the signs of fitted kernel coefficients are not determined. -/
theorem attenuation :
    ∃ a b : ℝ, 0.97 < a ∧ a ≤ 1 ∧ 0 < b ∧ b ≤ 0.25 ∧
      ∀ x, average π 0.1 x = a * sin (π * x) ∧
        average (8 * π) 0.1 x = b * sin (8 * π * x) := by
  have hp := Real.pi_pos
  have h := Real.pi_lt_four
  refine ⟨sin (π * 0.1) / (π * 0.1), sin (8 * π * 0.1) / (8 * π * 0.1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    have hs : (π * 0.1) ^ 2 < 0.16 := by
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 4 + π by positivity)]
    linarith only [mul_lt_mul_of_pos_right hs (show 0 < π * 0.1 by positivity),
      sin_gt_sub_cube (show 0 < π * 0.1 by positivity), hp]
  · exact (div_le_one (by positivity)).mpr (sin_le (by positivity))
  · exact div_pos (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)) (by positivity)
  · rw [div_le_iff₀ (by positivity), ← sin_pi_sub (8 * π * 0.1)]
    linarith only [sin_le (show 0 ≤ π - 8 * π * 0.1 by linarith)]
  · intro x
    rw [average_eq _ _ _ hp (by positivity), average_eq _ _ _ (by positivity) (by positivity)]
    exact ⟨mul_comm _ _, mul_comm _ _⟩

#print axioms attenuation

end NonLocalLib.Application.L1Frequency
