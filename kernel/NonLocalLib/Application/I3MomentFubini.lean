module

public import NonLocalLib.Application.I3MomentFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute integrability of the two-frequency representation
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

variable [NeZero n]

def mixed (σ : ℝ) (f : X → ℂ) (x ξ z : X) :=
  (factor σ ξ z:ℂ) * (wave x ξ * f ξ)

theorem mixed_norm (hσ : σ ∈ Ioo (0:ℝ) 2) (x ξ : X) :
    (∫ z, ‖mixed σ f x ξ z‖) = ‖weighted σ f ξ‖ := by
  have hn : 0 ≤ power σ ξ := rpow_nonneg (by positivity) _
  simp only [mixed,norm_mul,Complex.norm_real,Real.norm_of_nonneg (factor_nn hσ _ _),
    wave_norm,one_mul,integral_mul_const,factor_value hσ,weighted,Real.norm_of_nonneg hn]

theorem mixed_int (hσ : σ ∈ Ioo (0:ℝ) 2) (hf : Integrable f)
    (hw : Integrable (weighted σ f)) (x : X) :
    Integrable (Function.uncurry (mixed σ f x)) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (Function.uncurry (mixed σ f x)) (volume.prod volume) :=
    (factor_meas σ).complex_ofReal.aestronglyMeasurable.mul (wave_int hf x).1.comp_fst
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ (fun ξ =>
    ((factor_int hσ ξ).ofReal (𝕜:=ℂ)).mul_const (wave x ξ*f ξ)),?_⟩
  simp only [Function.uncurry,mixed_norm hσ]
  exact hw.norm

theorem mixed_freq (hσ : σ ∈ Ioo (0:ℝ) 2) (x : X) :
    (∫ ξ, ∫ z, mixed σ f x ξ z) = 𝓕⁻ (weighted σ f) x := by
  simp_rw [mixed,integral_mul_const,integral_complex_ofReal,factor_value hσ,inverse]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  unfold weighted
  ring

end NonLocalLib.Application.I3.Moment
