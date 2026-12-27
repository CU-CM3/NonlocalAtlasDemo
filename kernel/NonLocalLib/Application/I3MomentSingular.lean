module

public import NonLocalLib.Application.I3MomentPhysical
public import NonLocalLib.Application.I3MomentComplexGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# At a point of vanishing the symmetric difference is twice the exterior integral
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

theorem second_far (hw : Silent w Ω) (hx : x ∈ Ω) (hd : (n:ℝ) < d) :
    (∫ z, (radial d z:ℂ) * secondDiff w x z) = -(2 * ∫ y, far w d x y) := by
  let G := fun z => far w d x (x+z)
  have hi : Integrable G := (far_int hw hx hd).comp_add_left x
  have hj : Integrable (fun z => G (-z)) := hi.comp_neg
  have e (z : X) : (radial d z:ℂ) * secondDiff w x z = -(G z + G (-z)) := by
    simp only [G,far,secondDiff,hw.zero x hx,mul_zero,add_sub_cancel_left,
      sub_eq_add_neg x z,norm_neg,radial,Complex.real_smul]
    ring
  simp_rw [e]
  rw [integral_neg,integral_add hi hj,integral_neg_eq_self,two_mul]
  unfold G
  rw [integral_add_left_eq_self]

theorem silent_inverse (hf : Integrable f) (ho : IsOpen Ω)
    (hz : ∀ x ∈ Ω, 𝓕⁻ f x = 0) : Silent (𝓕⁻ f) Ω := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar (innerSL ℝ).continuous₂ hf
  refine ⟨?_,⟨∫ y, ‖f y‖,?_⟩,ho,hz⟩
  · simp_rw [show (𝓕⁻ f) = fun x => 𝓕 f (-x) from funext (Real.fourierInv_eq_fourier_neg f)]
    exact hc.comp continuous_neg
  · intro x
    rw [Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _

theorem silent_unique [NeZero n] (hσ : σ ∈ Ioo (0:ℝ) 2)
    (hf : Integrable f) (hw : Integrable (weighted σ f))
    (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hz : ∀ x ∈ Ω, 𝓕⁻ f x = 0) (hΔ : ∀ x ∈ Ω, 𝓕⁻ (weighted σ f) x = 0) :
    𝓕⁻ f = 0 := by
  have h := silent_inverse hf ho hz
  have hd : (n:ℝ) < exponent X σ := by simpa [exponent,Space] using hσ.1
  refine far_unique h hd ?_ hne
  intro x hx
  have he := hΔ x hx
  rw [multiplier_value hσ hf hw,second_far h hx hd] at he
  have hp : (coefficient X σ:ℂ) ≠ 0 := by exact_mod_cast (coefficient_pos hσ).ne'
  simpa [hp] using he

#print axioms silent_unique

end NonLocalLib.Application.I3.Moment
