module

public import NonLocalLib.Application.C9RotationCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The double L² transform is reflection
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

theorem twice (U : Spectrum n) : wave n (wave n U) = flip n U := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := X) (F := ℂ) (μ := volume)
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
  refine hd.induction_on (p := fun f => wave n (wave n f) = flip n f) U
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro φ
  change 𝓕 (𝓕 (φ.toLp 2)) = flip n (φ.toLp 2)
  rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  have ha : ∀ᵐ x, φ.toLp 2 volume x = φ x :=
    φ.coeFn_toLp (p := 2) (by norm_num) volume
  filter_upwards [(𝓕 (𝓕 φ)).coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0),flip_ae (φ.toLp 2),
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae ha] with x h1 h2 h3
  rw [h1,h2,h3,SchwartzMap.fourier_coe]
  have h := congrArg (fun f : 𝓢(X,ℂ) => f (-x)) (show 𝓕⁻ (𝓕 φ) = φ by simp)
  simpa only [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,neg_neg] using h

theorem analytic (U : Spectrum n) (hi : Integrable (wave n U : X → ℂ)) :
    ∀ᵐ x, 𝓕 (wave n U : X → ℂ) x = U (-x) := by
  have h := integral_wave hi (U:=wave n U) EventuallyEq.rfl
  rw [twice U] at h
  exact h.symm.trans (flip_ae U)

end NonLocalLib.Application.C9.Rotation
