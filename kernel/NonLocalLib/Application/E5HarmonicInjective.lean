module

public import NonLocalLib.Application.E5HarmonicModes
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · A real orthogonality test in Fourier coordinates

Translations of a real horizontal test only give the real part of a
complex Fourier pairing. They determine the part invariant under
conjugation combined with frequency reflection.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Harmonic
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

variable {G : E → ℂ}

theorem fourier_injective (hG : Integrable G) (hz : ∀ x, 𝓕 G x = 0) :
    ∀ᵐ ξ, G ξ = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hG.locallyIntegrable
  intro φ hd hk
  let f : tests E := ⟨φ,hd,hk⟩
  let g : SchwartzMap E ℂ := 𝓕⁻ (packet f)
  have h₁ : ∫ ξ, 𝓕 (g : E → ℂ) ξ • G ξ = ∫ x, g x • 𝓕 G x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
      continuous_fourierChar continuous_inner g.integrable hG
  have h₂ : 𝓕 (g : E → ℂ) = complexify φ := by
    rw [← SchwartzMap.fourier_coe]
    unfold g
    rw [FourierTransform.fourier_fourierInv_eq]
    rfl
  simp only [h₂,hz,smul_zero,integral_zero,complexify,Complex.coe_smul] at h₁
  exact h₁

def reflect (G : E → ℂ) (ξ : E) := conj (G (-ξ))

theorem reflected (G : E → ℂ) (z : E) : 𝓕 (reflect G) z = conj (𝓕 G z) := by
  rw [Real.fourier_eq,Real.fourier_eq,← integral_conj]
  rw [← integral_neg_eq_self (fun ξ => _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    simp only [reflect,neg_neg,inner_neg_left,Circle.smul_def,smul_eq_mul,
      map_mul,fourierChar.map_neg_eq_inv,Circle.coe_inv_eq_conj,starRingEnd_self_apply]

theorem symmetric_zero (hG : Integrable G) (hz : ∀ z, (𝓕 G z).re = 0) :
    ∀ᵐ ξ, G ξ + conj (G (-ξ)) = 0 := by
  have hr : Integrable (reflect G) :=
    (Complex.conjCLE.integrable_comp_iff).mpr hG.comp_neg
  apply fourier_injective (hG.add hr)
  intro z
  have he : 𝓕 (G + reflect G) z = 𝓕 G z + 𝓕 (reflect G) z := by
    simp only [Real.fourier_eq,Pi.add_apply,smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff z).mpr hG)
      ((Real.fourierIntegral_convergent_iff z).mpr hr)
  rw [he,reflected]
  apply Complex.ext <;> simp [hz]

end NonLocalLib.Application.E5Harmonic
