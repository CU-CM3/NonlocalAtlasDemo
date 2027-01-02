module

public import NonLocalLib.Kernel.GaussianMixture
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fourier transform and loss of the Gaussian mixture
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.GaussianPacket

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Real Module
open scoped FourierTransform

def freq (n : ℕ) (ξ : ℝ) := weight n * base (width n * ξ)

theorem transform_scalar (f : ℝ → ℝ) (a ξ : ℝ) :
    𝓕 (fun x => (↑(a * f x) : ℂ)) ξ = (a:ℂ) * 𝓕 (fun x => (f x : ℂ)) ξ := by
  rw [Real.fourier_eq,Real.fourier_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.ofReal_mul]
  exact mul_left_comm (Real.fourierChar (-⟪x,ξ⟫) : ℂ) _ _

theorem part_fourier (n : ℕ) (ξ : ℝ) :
    𝓕 (fun x => (part n x : ℂ)) ξ = (freq n ξ : ℂ) := by
  unfold part freq
  rw [transform_scalar,spread_fourier (width_pos n),Complex.ofReal_mul]

theorem mix_fourier (ξ : ℝ) : 𝓕 (fun x => (mix x : ℂ)) ξ = ↑(∑' n, freq n ξ) := by
  let f (n : ℕ) (x : ℝ) := Real.fourierChar (-⟪x,ξ⟫) • (part n x : ℂ)
  have hi (n : ℕ) : Integrable (f n) :=
    (Real.fourierIntegral_convergent_iff ξ).mpr (part_int n).ofReal
  have hn : Summable (fun n => ∫ x, ‖f n x‖) := by
    simp only [f,Circle.norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (part_pos _ _),
      part_mass]
    exact weights
  have h (x : ℝ) : Real.fourierChar (-⟪x,ξ⟫) • (mix x : ℂ) = ∑' n, f n x := by
    rw [mix,Complex.ofReal_tsum]
    change (Real.fourierChar (-⟪x,ξ⟫) : ℂ) * (∑' n, (part n x : ℂ)) =
      ∑' n, (Real.fourierChar (-⟪x,ξ⟫) : ℂ) * (part n x : ℂ)
    rw [tsum_mul_left]
  rw [Real.fourier_eq,Complex.ofReal_tsum]
  simp_rw [h]
  rw [← integral_tsum_of_summable_integral_norm hi hn]
  apply tsum_congr
  intro n
  rw [← part_fourier,Real.fourier_eq]

theorem law_fourier (ξ : ℝ) :
    𝓕 (fun x => (law x : ℂ)) ξ = ↑(mass⁻¹ * ∑' n, freq n ξ) := by
  unfold law
  rw [transform_scalar,mix_fourier,Complex.ofReal_mul]

def drop (n : ℕ) (c x : ℝ) := weight n * (1 - exp (-(c * width n ^ 2 * x ^ 2)))

theorem drop_pos {c : ℝ} (hc : 0 < c) (x : ℝ) (n : ℕ) : 0 ≤ drop n c x :=
  mul_nonneg (weight_pos n).le (sub_nonneg.mpr (exp_le_one_iff.mpr (by
    have := width_pos n
    exact neg_nonpos.mpr (by positivity))))

theorem drop_le (n : ℕ) (c x : ℝ) : drop n c x ≤ weight n :=
  mul_le_of_le_one_right (weight_pos n).le (sub_le_self _ (exp_pos _).le)

theorem drops {c : ℝ} (hc : 0 < c) (x : ℝ) : Summable (fun n => drop n c x) :=
  Summable.of_nonneg_of_le (drop_pos hc x) (fun n => drop_le n c x) weights

def angularDrop (x : ℝ) :=
  1 - (𝓕 (fun y => (law y : ℂ)) ((2*π)⁻¹ * x)).re

def rate := 1 / (4 * π)

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem loss_eq (x : ℝ) : angularDrop x = mass⁻¹ * ∑' n, drop n rate x := by
  let ξ := (2*π)⁻¹ * x
  have he (n : ℕ) : freq n ξ = weight n - drop n rate x := by
    unfold freq drop base
    have h : -π * (width n * ξ)^2 = -(rate * width n ^ 2 * x ^ 2) := by
      unfold ξ rate
      field_simp
      ring
    rw [h]
    ring
  unfold angularDrop
  rw [law_fourier,Complex.ofReal_re]
  change 1 - mass⁻¹ * ∑' n, freq n ξ = _
  simp_rw [he]
  rw [weights.tsum_sub (drops rate_pos x),mul_sub]
  change 1 - (mass⁻¹ * mass - _) = _
  rw [inv_mul_cancel₀ mass_pos.ne',sub_sub_cancel]

end NonLocalLib.Kernel.GaussianPacket
