module

public import NonLocalLib.Application.I3MomentSeparation
public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Represent arbitrary Sobolev distributions by undoing the Bessel weight in Fourier space

The representation is obtained from Mathlib's MemSobolev, without assuming smoothness of a distribution.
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

def bracket (r : ℝ) (ξ : X) : ℂ := ((1+‖ξ‖^2)^(r/2):ℝ)

theorem bracket_growth (r : ℝ) : Function.HasTemperateGrowth (bracket (n:=n) r) := by
  unfold bracket
  fun_prop

theorem bracket_cancel (r : ℝ) (ξ : X) : bracket (-r) ξ * bracket r ξ = 1 := by
  rw [bracket,bracket,← Complex.ofReal_mul,← Real.rpow_add (by positivity),
    show -r/2+r/2 = 0 by ring,rpow_zero,Complex.ofReal_one]

def boost (r : ℝ) (φ : SchwartzMap X ℂ) := SchwartzMap.smulLeftCLM ℂ (bracket r) φ

theorem boost_eval (r : ℝ) (φ : SchwartzMap X ℂ) (ξ : X) :
    boost r φ ξ = bracket r ξ * φ ξ :=
  SchwartzMap.smulLeftCLM_apply_apply (bracket_growth r) φ ξ

theorem boost_cancel (r : ℝ) (φ : SchwartzMap X ℂ) :
    boost (-r) (boost r φ) = φ := by
  ext ξ
  simp only [boost_eval,← mul_assoc,bracket_cancel,one_mul]

/-- The frequency data of a Sobolev distribution of order -r. -/
def data (h : MemSobolev (-r) 2 T) : Lp ℂ 2 (volume : Measure X) :=
  Classical.choose (memSobolev_iff_exists_smulLeftCLM_fourier.mp h)

def spectrum (h : MemSobolev (-r) 2 T) (ξ : X) := bracket r ξ * data h ξ

theorem dual (h : MemSobolev (-r) 2 T) (φ : SchwartzMap X ℂ) :
    T φ = ∫ ξ, spectrum h ξ * 𝓕⁻ φ ξ := by
  have hspec : smulLeftCLM ℂ (bracket (-r)) (𝓕 T) = Lp.toTemperedDistribution (data h) :=
    Classical.choose_spec (memSobolev_iff_exists_smulLeftCLM_fourier.mp h)
  have he := DFunLike.congr_fun hspec (boost r (𝓕⁻ φ))
  rw [smulLeftCLM_apply_apply] at he
  change 𝓕 T (boost (-r) (boost r (𝓕⁻ φ))) = _ at he
  rw [boost_cancel,TemperedDistribution.fourier_apply,FourierTransform.fourier_fourierInv_eq,
    Lp.toTemperedDistribution_apply] at he
  rw [he]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [boost_eval,smul_eq_mul,spectrum]
  ring

end NonLocalLib.Application.I3.Moment
