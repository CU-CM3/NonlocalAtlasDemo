module

public import NonLocalLib.Application.I3MomentSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute integrability after smoothing the distribution and its fractional Laplacian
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

open scoped SchwartzMap ContDiff
open TemperedDistribution
variable {T : TemperedDistribution (Space n) ℂ} {φ : SchwartzMap (Space n) ℂ}

def regularized (h : MemSobolev (-r) 2 T) (φ : SchwartzMap X ℂ) (ξ : X) :=
  spectrum h ξ * 𝓕⁻ φ ξ

theorem regularized_int (h : MemSobolev (-r) 2 T) (φ : SchwartzMap X ℂ) :
    Integrable (regularized h φ) := by
  have hi := (Lp.memLp (data h)).integrable_mul
    ((boost r (𝓕⁻ φ)).memLp 2 (by simp))
  refine hi.congr (ae_of_all _ fun ξ => ?_)
  simp only [regularized,spectrum,Pi.mul_apply,boost_eval]
  ring

theorem order_bound (hσ : σ ∈ Ioo (0:ℝ) 2) (ξ : X) :
    power σ ξ ≤ (2*π)^σ * (1+‖ξ‖^2) := by
  rw [power,Real.mul_rpow (by positivity) (norm_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total ‖ξ‖ 1 with h|h
  · exact (rpow_le_one (norm_nonneg _) h hσ.1.le).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  rw [← Real.rpow_two]
  exact (Real.rpow_le_rpow_of_exponent_le h hσ.2.le).trans (le_add_of_nonneg_left one_pos.le)

theorem regularized_weighted (h : MemSobolev (-r) 2 T) (φ : SchwartzMap X ℂ)
    (hσ : σ ∈ Ioo (0:ℝ) 2) : Integrable (weighted σ (regularized h φ)) := by
  let ψ := boost r (𝓕⁻ φ)
  have hi := (Lp.memLp (data h)).integrable_mul ((boost 2 ψ).memLp 2 (by simp))
  apply (hi.norm.const_mul ((2*π)^σ)).mono'
  · have hm : Measurable (fun ξ : X => (power σ ξ:ℂ)) := by unfold power;fun_prop
    exact hm.aestronglyMeasurable.mul (regularized_int h φ).1
  filter_upwards with ξ
  have he : regularized h φ ξ = data h ξ * ψ ξ := by
    unfold regularized spectrum ψ
    rw [boost_eval]
    ring
  rw [weighted,he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ power σ ξ by
    unfold power;positivity),Pi.mul_apply,boost_eval 2 ψ ξ,show bracket 2 ξ = Complex.ofReal (1+‖ξ‖^2) by
      rw [bracket,div_self (by positivity : (2:ℝ) ≠ 0),Real.rpow_one],
    norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (order_bound hσ ξ) (by positivity : 0 ≤ ‖data h ξ‖*‖ψ ξ‖)).trans_eq ?_
  ring

end NonLocalLib.Application.I3.Moment
