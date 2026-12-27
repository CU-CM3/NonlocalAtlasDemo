module

public import NonLocalLib.Application.C9DirichletIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching the normalized symbol with the directed kernel on smooth tests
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


theorem positive (s : ℝ) (ξ : X) (j : Fin n) :
    derivSymbol s ξ j = positiveSymbol s ξ j := by
  by_cases he : ξ = 0
  · simp [he,derivSymbol,positiveSymbol,unitCoord]
  have hp := norm_pos_iff.mpr he
  rw [derivSymbol,positiveSymbol,unitCoord,Real.mul_rpow (by positivity) hp.le,
    Real.rpow_sub hp,Real.rpow_one]
  push_cast
  ring

theorem symbol_odd (s : ℝ) (ξ : X) (j : Fin n) :
    conj (derivSymbol s ξ j) = -derivSymbol s ξ j := by
  simp [derivSymbol]

theorem test_wave [NeZero n] (hs : 0 < s) (hl : s < 1)
    (hd : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (j : Fin n)
    (U V : Field n) (hu : (U : X → ℝ) =ᵐ[volume] v)
    (hv : (V : X → ℝ) =ᵐ[volume] partialRiesz s v j) :
    ∀ᵐ ξ ∂volume, trans n V ξ = derivSymbol s ξ j * trans n U ξ := by
  have hi := hd.continuous.integrable_of_hasCompactSupport (μ := volume) hk
  filter_upwards [integral_trans hi U hu,
    integral_trans (partial_integrable hs hl hd hk j).1 V hv] with ξ hu hv
  rw [hu,hv,partial_transform hs hl hd hk,positive]

theorem embedded_pair (u v : Field n) :
    inner ℂ (trans n u) (trans n v) = (↑(∫ x, u x*v x) : ℂ) := by
  change inner ℂ (𝓕 (embed n u)) (𝓕 (embed n v)) = _
  rw [Lp.inner_fourier_eq,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [embed_ae u,embed_ae v] with x ha hb
  rw [ha,hb,RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_mul,mul_comm]

theorem skew_spectrum {U V F G : Field n} {j : Fin n}
    (hu : ∀ᵐ ξ ∂volume, trans n V ξ = derivSymbol s ξ j * trans n U ξ)
    (hf : ∀ᵐ ξ ∂volume, trans n G ξ = derivSymbol s ξ j * trans n F ξ) :
    (∫ x, V x*F x) = -(∫ x, U x*G x) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg,← embedded_pair,← embedded_pair,L2.inner_def,L2.inner_def,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hu,hf] with ξ h1 h2
  rw [h1,h2,RCLike.inner_apply,RCLike.inner_apply,map_mul,symbol_odd]
  ring

end NonLocalLib.Application.C9.Dirichlet
