module

public import NonLocalLib.Application.I3MomentFubini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compute the symmetric difference from the inverse Fourier integral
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

variable [NeZero n]

def secondDiff (w : X → ℂ) (x z : X) := 2 * w x - w (x+z) - w (x-z)

theorem mixed_physical (hf : Integrable f) (σ : ℝ) (x z : X) :
    (∫ ξ, mixed σ f x ξ z) =
      (coefficient X σ : ℂ) * ((radial (exponent X σ) z:ℂ) * secondDiff (𝓕⁻ f) x z) := by
  unfold secondDiff
  simp_rw [inverse]
  have hi : Integrable (fun ξ => 2 * (wave x ξ * f ξ) - wave (x+z) ξ * f ξ) :=
    ((wave_int hf x).const_mul 2).sub (wave_int hf (x+z))
  rw [← integral_const_mul,← integral_sub ((wave_int hf x).const_mul 2) (wave_int hf (x+z)),
    ← integral_sub hi (wave_int hf (x-z)),
    ← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [mixed,factor,Complex.ofReal_mul]
  rw [mul_assoc (coefficient X σ : ℂ),mul_assoc (radial (exponent X σ) z:ℂ),
    ← mul_assoc (phase z ξ:ℂ),mixed_wave]
  ring

theorem multiplier_value (hσ : σ ∈ Ioo (0:ℝ) 2) (hf : Integrable f)
    (hw : Integrable (weighted σ f)) (x : X) :
    𝓕⁻ (weighted σ f) x = (coefficient X σ:ℂ) *
      ∫ z, (radial (exponent X σ) z:ℂ) * secondDiff (𝓕⁻ f) x z := by
  rw [← mixed_freq hσ,integral_integral_swap (mixed_int hσ hf hw x)]
  simp_rw [mixed_physical hf,integral_const_mul]

end NonLocalLib.Application.I3.Moment
