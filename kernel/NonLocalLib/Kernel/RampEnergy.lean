module

public import NonLocalLib.Kernel.PhaseCost
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gagliardo energy in increment coordinates

Use extended nonnegative integrals throughout. Infinite energy is permitted.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Function
open scoped ENNReal

namespace NonLocalLib.Kernel.PhaseChain

variable {δ H ε : ℝ} {N : ℕ} {f : ℝ → ℝ}

def radial (ε h : ℝ) : ℝ≥0∞ := ENNReal.ofReal (|h| ^ (ε - 2))

def density (ε : ℝ) (f : ℝ → ℝ) (h : ℝ) : ℝ≥0∞ := radial ε h * slice f h

/-- Squared Gagliardo seminorm on (−1,1) at order (1−ε)/2. -/
def energy (ε : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in domain, ∫⁻ y in domain,
    ENNReal.ofReal (|y-x| ^ (ε-2) * (f y - f x) ^ 2)

theorem radial_measurable (ε : ℝ) : Measurable (radial ε) := by
  unfold radial
  fun_prop

theorem density_measurable (ε : ℝ) (hf : Measurable f) : Measurable (density ε f) :=
  (radial_measurable ε).mul (slice_measurable hf)

/-- The change of variables is valid without assuming finite seminorm. -/
theorem energy_eq (ε : ℝ) (hf : Measurable f) :
    energy ε f = ∫⁻ h, density ε f h := by
  let g := fun h x => radial ε h * expense f h x
  have hm : Measurable (uncurry g) :=
    ((radial_measurable _).comp measurable_fst).mul (expense_measurable hf)
  have he (h : ℝ) : density ε f h = ∫⁻ x, g h x :=
    (lintegral_const_mul _ (expense_at hf h)).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hI : MeasurableSet domain := measurableSet_Ioo
  unfold energy
  rw [← lintegral_indicator hI]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ domain
  · rw [indicator_of_mem hx, ← lintegral_indicator hI,
      ← lintegral_add_left_eq_self _ x]
    apply lintegral_congr
    intro h
    by_cases hy : x+h ∈ domain
    · rw [indicator_of_mem hy, add_sub_cancel_left, ENNReal.ofReal_mul
        (Real.rpow_nonneg (abs_nonneg _) _)]
      simp [g, radial, expense, cost, hx, hy]
    · simp [hy, g, expense, cost]
  · simp [hx, g, expense, cost]

/-- Dilation in a nonnegative integral, including infinite values. -/
theorem dilation {g : ℝ → ℝ≥0∞} (hg : Measurable g) {r : ℝ} (hr : 0 < r) :
    (∫⁻ h, g (h / r)) = ENNReal.ofReal r * ∫⁻ h, g h := by
  have hscale : (fun h => h / r) = (fun h : ℝ => r⁻¹ • h) :=
    funext fun h => by rw [smul_eq_mul, div_eq_mul_inv, mul_comm]
  have h := lintegral_map (μ := volume) hg
    (show Measurable (fun h : ℝ => r⁻¹ • h) by fun_prop)
  rw [Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'), lintegral_smul_measure] at h
  simp only [Module.finrank_self, pow_one, inv_inv, abs_of_pos hr, smul_eq_mul] at h
  simpa only [hscale, smul_eq_mul, div_eq_mul_inv, mul_comm r⁻¹] using h.symm

/-- After weighting, the cost of N translated short edges reduces to one
rescaled density with a factor N^(ε−1). -/
theorem weighted_lower (hδ : 0 < δ) (hH : H ∈ Ioo (2*δ) 1) (hn : 0 < N)
    (hh : 2 * (H / N) ≤ δ) (hf : Measurable f) (hl : Lift δ f) (ε : ℝ) :
    ENNReal.ofReal (π^2 / 2) * ENNReal.ofReal (H ^ (ε-1)) ≤
      density ε f H + ENNReal.ofReal ((N:ℝ) ^ (ε-1)) * density ε f (H/N) := by
  have h0 : 0 < H := by linarith [hH.1]
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hs := mul_le_mul_right (slice_lower hδ hH hn hh hf hl) (radial ε H)
  have he : radial ε H * ENNReal.ofReal (π^2 * (H/2)) =
      ENNReal.ofReal (π^2/2) * ENNReal.ofReal (H ^ (ε-1)) := by
    rw [radial, abs_of_pos h0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show ε-1 = ε-2+1 by ring, Real.rpow_add_one h0.ne']
    ring
  have hscale : radial ε H * N = ENNReal.ofReal ((N:ℝ) ^ (ε-1)) * radial ε (H/N) := by
    rw [radial, radial, abs_of_pos h0, abs_of_pos (div_pos h0 hN), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow h0.le hN.le, show ε-1 = ε-2+1 by ring, Real.rpow_add_one hN.ne']
    field_simp
  rw [he, mul_add, ← mul_assoc, hscale, mul_assoc] at hs
  exact hs

end NonLocalLib.Kernel.PhaseChain
