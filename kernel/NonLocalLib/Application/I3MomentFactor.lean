module

public import NonLocalLib.Application.I3MomentWave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reuse the E6 calibration for every Fourier frequency
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3.Moment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace FourierTransform
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t : ℝ} {k : ℕ}
local notation "X" => Space n

variable {u g : Space n → ℝ} {w f : Space n → ℂ}
variable {x y v c : Space n} {Ω : Set (Space n)}

open E6Continue.Spectral E6Conservation E12Energy
open scoped ComplexConjugate
variable {σ : ℝ} {ξ z : Space n}

def power (σ : ℝ) (ξ : X) := (2 * π * ‖ξ‖)^σ

def weighted (σ : ℝ) (f : X → ℂ) (ξ : X) := (power σ ξ:ℂ) * f ξ

variable [NeZero n]

def factor (σ : ℝ) (ξ z : X) :=
  coefficient X σ * (radial (exponent X σ) z * phase z ξ)

theorem factor_nn (hσ : σ ∈ Ioo (0:ℝ) 2) (ξ z : X) : 0 ≤ factor σ ξ z :=
  mul_nonneg (coefficient_pos hσ).le
    (mul_nonneg (rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))

theorem factor_meas (σ : ℝ) : Measurable (Function.uncurry (factor (n:=n) σ)) := by
  have h : Continuous (fun p : X × X => ⟪p.2,p.1⟫) := continuous_snd.inner continuous_fst
  have hc := continuous_subtypeVal.comp (continuous_fourierChar.comp h)
  unfold Function.uncurry factor radial phase
  apply Measurable.mul measurable_const
  apply Measurable.mul (by fun_prop)
  exact ((hc.sub continuous_const).norm.pow 2).measurable

theorem factor_value (hσ : σ ∈ Ioo (0:ℝ) 2) (ξ : X) :
    (∫ z, factor σ ξ z) = power σ ξ := by
  rw [power,← calibrated hσ ξ,symbol,← integral_const_mul]
  rfl

theorem factor_int (hσ : σ ∈ Ioo (0:ℝ) 2) (ξ : X) : Integrable (factor σ ξ) := by
  by_cases he : ξ = 0
  · rw [he,show factor σ (0:X) = 0 by funext z;simp [factor,phase]]
    exact integrable_zero _ _ _
  have hp : 0 < power σ ξ :=
    rpow_pos_of_pos (mul_pos (by positivity) (norm_pos_iff.mpr he)) _
  by_contra hn
  exact hp.ne' ((factor_value hσ ξ).symm.trans (integral_undef hn))

end NonLocalLib.Application.I3.Moment
