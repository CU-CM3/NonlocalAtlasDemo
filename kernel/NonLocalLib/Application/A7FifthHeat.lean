module

public import NonLocalLib.Application.A7FifthAngular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Real and distributional meaning of the comparison flow

The heat field is the inverse transform of its integrable Fourier
profile. Test against every Schwartz function to recover exactly
this transform. Hermitian symmetry gives real physical values.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Real Topology Module NonLocalLib.Kernel.Convolution
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
variable {a A b r t : ℝ} {x ξ : X}

open FourierTransform NonLocalLib.Kernel.L1Inversion
open scoped SchwartzMap
variable {F : X → ℂ}

theorem transformed_heat (hf : Integrable F) (φ : 𝓢(X,ℂ)) :
    (∫ x, 𝓕 φ x • 𝓕⁻ F x) = ∫ ξ, φ ξ • F ξ := by
  have he := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ X)
    (μ := volume) (ν := volume) continuous_fourierChar (continuous_inner.neg)
    (𝓕 φ).integrable hf
  have hl : (-innerₗ X).flip = -innerₗ X := by
    ext u v
    exact congrArg Neg.neg (real_inner_comm _ _)
  rw [hl] at he
  have aux : (∫ ξ, 𝓕⁻ (𝓕 φ) ξ • F ξ) = ∫ x, 𝓕 φ x • 𝓕⁻ F x := by
    simp_rw [SchwartzMap.fourierInv_coe]
    exact he
  rwa [fourierInv_fourier_eq,eq_comm] at aux

theorem wave_symmetry (u : State X) (ξ : X) :
    wave u (-ξ) = conj (wave u ξ) := by
  rw [wave,Real.fourier_eq,Real.fourier_eq,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [inner_neg_right,neg_neg,Circle.smul_def,smul_eq_mul,map_mul,
    fourierChar.map_neg_eq_inv,Circle.coe_inv_eq_conj,starRingEnd_self_apply,
    complexify,Complex.conj_ofReal]

theorem real_heat (u : State X) (a A t : ℝ) (x : X) :
    conj (density (heat a A) (wave u) t x) = density (heat a A) (wave u) t x := by
  rw [density,Real.fourierInv_eq,← integral_conj]
  rw [← integral_neg_eq_self (fun ξ => _)]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [inner_neg_left,Circle.smul_def,smul_eq_mul,profile,heat,norm_neg,
    wave_symmetry,map_mul,fourierChar.map_neg_eq_inv,Circle.coe_inv_eq_conj,
    starRingEnd_self_apply,Complex.conj_ofReal]

theorem initial_heat (a A : ℝ) {u : State X} (hu : Integrable (wave u)) :
    density (heat a A) (wave u) 0 =ᵐ[volume] complexify (⇑u) := by
  have hp : profile (heat a A) (wave u) 0 = wave u := by
    funext ξ
    simp [profile]
  rw [density,hp]
  exact representative (embed_integrable (L1.integrable_coeFn _)) hu

#print axioms transformed_heat
#print axioms real_heat

end NonLocalLib.Application.A7.Fifth
