module

public import NonLocalLib.Application.I3MomentSingular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separate complex integrable spectra using real signed measures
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

theorem real_separation (hu : Integrable u)
    (h : ∀ x, (∫ ξ, wave x ξ * (u ξ:ℂ)) = 0) : u =ᵐ[volume] 0 := by
  apply signed_unique (MeasurableEquiv.refl X) hu
  intro v
  have hv (ξ : X) : wave ((2*π)⁻¹ • v) ξ = oscillation v ξ := by
    rw [wave,real_inner_smul_left,Real.fourierChar_apply,
      mul_inv_cancel_left₀ (by positivity : 2*π ≠ 0),real_inner_comm,oscillation]
  have he := h ((2*π)⁻¹ • v)
  simp_rw [hv] at he
  simpa only [phaseTest,MeasurableEquiv.refl_apply,mul_comm] using he

theorem separate (hf : Integrable f) (hz : 𝓕⁻ f = 0) : f =ᵐ[volume] 0 := by
  have h (x : X) : (∫ ξ, wave x ξ * f ξ) = 0 := (inverse f x).symm.trans (congrFun hz x)
  have hc : Integrable (fun x => conj (f x)) :=
    hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.1)
      (ae_of_all _ fun _ => by simp)
  have h' (x : X) : (∫ ξ, wave x ξ * conj (f ξ)) = 0 := by
    have he := congrArg (starRingEnd ℂ) (h (-x))
    rw [map_zero,← integral_conj] at he
    simpa only [wave_neg,map_mul,starRingEnd_self_apply] using he
  have hr : (fun ξ => (f ξ).re) =ᵐ[volume] 0 := by
    apply real_separation (u:=fun ξ => (f ξ).re) hf.re
    intro x
    simp only [Complex.re_eq_add_conj,← mul_div_assoc,mul_add]
    rw [integral_div,integral_add (wave_int hf x) (wave_int hc x),h,h',add_zero,zero_div]
  have hi : (fun ξ => (f ξ).im) =ᵐ[volume] 0 := by
    apply real_separation (u:=fun ξ => (f ξ).im) hf.im
    intro x
    simp only [Complex.im_eq_sub_conj,← mul_div_assoc,mul_sub]
    rw [integral_div,integral_sub (wave_int hf x) (wave_int hc x),h,h',sub_zero,zero_div]
  filter_upwards [hr,hi] with ξ h₁ h₂
  exact Complex.ext h₁ h₂

end NonLocalLib.Application.I3.Moment
