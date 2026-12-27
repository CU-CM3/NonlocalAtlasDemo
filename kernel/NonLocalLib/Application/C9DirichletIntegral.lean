module

public import NonLocalLib.Application.C9DirichletPoincare
public import NonLocalLib.Application.C9Composition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The L² transform agrees with the Fourier integral for integrable representatives
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {Ω : Set (Space n)}


theorem exchange {g h : X → ℂ} (hg : Integrable g) (hh : Integrable h) :
    (∫ x, 𝓕 g x * h x) = ∫ x, g x * 𝓕 h x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ X) continuous_fourierChar
    continuous_inner hg hh

theorem integral_wave {g : X → ℂ} (hg : Integrable g)
    {U : Spectrum n} (hu : (U : X → ℂ) =ᵐ[volume] g) :
    (wave n U : X → ℂ) =ᵐ[volume] 𝓕 g := by
  have hc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro φ hd hs
  let f := (E6Continue.Spectral.complex_compact hs).toSchwartzMap
    (E6Continue.Spectral.complex_smooth hd)
  have he := congrArg (fun l : 𝓢'(X,ℂ) => l f) (Lp.fourier_toTemperedDistribution_eq U)
  simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
    smul_eq_mul,SchwartzMap.fourier_coe] at he
  simp only [Complex.real_smul]
  change (∫ x, f x * (𝓕 U) x) = ∫ x, f x * 𝓕 g x
  rw [← he,← exchange f.integrable hg]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx]

theorem integral_trans (hf : Integrable f) (u : Field n) (hu : (u : X → ℝ) =ᵐ[volume] f) :
    ∀ᵐ ξ ∂volume, trans n u ξ = 𝓕 (toC f) ξ := by
  apply integral_wave (g := toC f) (hf.ofReal (𝕜 := ℂ)) (U := embed n u)
  filter_upwards [hu,embed_ae u] with x hx hu'
  rw [hu',hx]
  rfl

end NonLocalLib.Application.C9.Dirichlet
