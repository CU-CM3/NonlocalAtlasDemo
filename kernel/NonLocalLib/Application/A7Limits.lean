module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A7 · The logarithmic time scale and a strict spectral gap

Models of the two decay estimates, with all additional assumptions
explicit. The available author PDF differs in numbering from the
published edition.
-/

@[expose] public section

open Filter Topology Real

noncomputable section

namespace NonLocalLib.Application.A7Limits

/-- Exact logarithmic scaling of the radius in the multiplier. -/
theorem rescale (r : ℝ) :
    Tendsto (fun t : ℝ => t * (r / √(t * log t)) ^ 2 * log (r / √(t * log t)))
      atTop (𝓝 (-(r ^ 2) / 2)) := by
  by_cases hr : r = 0
  · simp [hr]
  have hlog : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (r := 1) one_pos).tendsto_div_nhds_zero
  have h := (((tendsto_log_atTop.const_div_atTop (log r)).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).add (hlog.comp tendsto_log_atTop) |>.div_const 2)
    ).const_mul (r ^ 2))
  rw [show -(r ^ 2) / 2 = r ^ 2 * (0 - (1 + 0) / 2) by ring]
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  have hl := log_pos ht
  simp only [Function.comp_apply]
  rw [log_div hr (by positivity), div_pow, sq_sqrt (by positivity),
    log_sqrt (by positivity), log_mul ht0.ne' hl.ne']
  field_simp

-- claim: A7-t5-1@1
/-- Logarithmic multiplier model. For a fixed radius r, assume the
relative remainder in the Fourier expansion along the scaled ray tends
to zero. Derive the limit of the multiplier and hence the factor c/2.
Uniform inversion and the treatment of frequencies away from zero are
outside this pointwise statement. -/
theorem logMultiplier (r c : ℝ) (J err : ℝ → ℝ)
    (small : Tendsto err atTop (𝓝 0))
    (expand : ∀ᶠ t : ℝ in atTop, J (r / √(t * log t)) - 1 =
      (c + err t) * (r / √(t * log t)) ^ 2 * log (r / √(t * log t))) :
    Tendsto (fun t : ℝ => exp (t * (J (r / √(t * log t)) - 1)))
      atTop (𝓝 (exp (-(c / 2) * r ^ 2))) := by
  have h := ((small.const_add c).mul (rescale r)).rexp
  rw [show -(c / 2) * r ^ 2 = (c + 0) * (-(r ^ 2) / 2) by ring]
  apply h.congr'
  filter_upwards [expand] with t ht
  rw [ht]
  congr 1
  ring

#print axioms logMultiplier

-- claim: A7-t3@1
/-- Uniform decay model for centered Neumann data. Assume the pointwise
Duhamel estimate after bounding the convolution by the L² decay, and a
strict margin d between the row mass and β. The margin is additional.
At equality this argument gives a factor of t in the integral. Neither
the gap nor the endpoint bound is claimed here. -/
theorem uniformDecay {X : Type*} (w : ℝ → X → ℝ) (a : X → ℝ)
    (B C β d : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 < d)
    (margin : ∀ x, d ≤ a x - β)
    (duhamel : ∀ t, 0 ≤ t → ∀ x, |w t x| ≤ exp (-a x * t) *
      (B + C * ∫ s in (0 : ℝ)..t, exp ((a x - β) * s))) :
    ∀ t, 0 ≤ t → ∀ x, |w t x| ≤ (B + C / d) * exp (-β * t) := by
  intro t ht x
  have hp := hd.trans_le (margin x)
  apply (duhamel t ht x).trans
  rw [intervalIntegral.integral_comp_mul_left exp hp.ne', integral_exp,
    smul_eq_mul, mul_zero, exp_zero]
  have h1 : exp (-a x * t) ≤ exp (-β * t) := by
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)
  have h2 : exp (-a x * t) * exp ((a x - β) * t) = exp (-β * t) := by
    rw [← exp_add]
    congr 1
    ring
  have h3 : C / (a x - β) ≤ C / d := div_le_div_of_nonneg_left hC hd (margin x)
  calc
    _ ≤ exp (-a x * t) * (B + C * ((a x - β)⁻¹ * exp ((a x - β) * t))) := by
      gcongr
      linarith
    _ = exp (-a x * t) * B + C / (a x - β) * exp (-β * t) := by
      rw [← h2, div_eq_mul_inv]
      ring
    _ ≤ exp (-β * t) * B + C / d * exp (-β * t) :=
      add_le_add (mul_le_mul_of_nonneg_right h1 hB)
        (mul_le_mul_of_nonneg_right h3 (exp_pos _).le)
    _ = _ := by ring

#print axioms uniformDecay

end NonLocalLib.Application.A7Limits
