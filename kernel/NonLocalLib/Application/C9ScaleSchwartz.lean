module

public import NonLocalLib.Application.C9ScaleLift
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Schwartz Bessel multipliers at every signed order
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Scale
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


theorem mask_temperate (n : ℕ) (s : ℝ) :
    Function.HasTemperateGrowth (mask (n:=n) s) := by
  let scale := (2*π) • ContinuousLinearMap.id ℝ (Space n)
  have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (-(s/2))).comp
    scale.hasTemperateGrowth
  have e : mask (n:=n) s = (fun x : Space n => (1+‖x‖^2)^(-(s/2))) ∘ scale := by
    funext x
    change (1+freqSq x)^(-(s/2)) = (1+‖(2*π) • x‖^2)^(-(s/2))
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),freqSq]
  rw [e]
  exact h

def embedS (n : ℕ) : 𝓢(Space n,ℝ) →L[ℝ] 𝓢(Space n,ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM

def complexS (n : ℕ) (s : ℝ) : 𝓢(Space n,ℝ) →L[ℝ] 𝓢(Space n,ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (mask s) ∘L embedS n

def realS (n : ℕ) (s : ℝ) : 𝓢(Space n,ℝ) →L[ℝ] 𝓢(Space n,ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM ∘L complexS n s

theorem embedS_eq (φ : 𝓢(X,ℝ)) : (embedS n φ).toLp 2 = embed n (φ.toLp 2) := by
  apply Lp.ext
  filter_upwards [(embedS n φ).coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0),
      embed_ae (φ.toLp 2),φ.coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0)] with x hx hy hz
  rw [hx,hy,hz]
  rfl

theorem complexS_wave (s : ℝ) (φ : 𝓢(X,ℝ)) :
    ∀ᵐ ξ, wave n ((complexS n s φ).toLp 2) ξ = bessel s ξ * trans n (φ.toLp 2) ξ := by
  have h : trans n (φ.toLp 2) = (𝓕 (embedS n φ)).toLp 2 := by
    rw [← SchwartzMap.toLp_fourier_eq,embedS_eq]
    rfl
  have h' : wave n ((complexS n s φ).toLp 2) = (𝓕 (complexS n s φ)).toLp 2 := by
    rw [← SchwartzMap.toLp_fourier_eq];rfl
  rw [h,h']
  filter_upwards [(𝓕 (complexS n s φ)).coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0),
      (𝓕 (embedS n φ)).coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0)] with ξ hx hy
  rw [hx,hy,complexS,ContinuousLinearMap.comp_apply,SchwartzMap.fourierMultiplierCLM_apply]
  simp only [FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (mask_temperate n s),Complex.real_smul,bessel]

end NonLocalLib.Application.C9.Scale
