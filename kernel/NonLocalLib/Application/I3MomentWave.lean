module

public import NonLocalLib.Application.I3MomentExterior
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plane waves and the symmetric difference for the order-σ multiplier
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

def wave (x ξ : X) : ℂ := fourierChar ⟪x,ξ⟫

theorem wave_norm (x ξ : X) : ‖wave x ξ‖ = 1 := Circle.norm_coe _

theorem wave_cont : Continuous (fun p : X × X => wave p.1 p.2) :=
  continuous_subtypeVal.comp (continuous_fourierChar.comp (continuous_fst.inner continuous_snd))

theorem wave_add (x z ξ : X) : wave (x+z) ξ = wave x ξ * wave z ξ := by
  simp [wave,inner_add_left,AddChar.map_add_eq_mul]

theorem wave_neg (x ξ : X) : wave (-x) ξ = conj (wave x ξ) := by
  simp [wave,inner_neg_left,Real.fourierChar_apply,← Complex.exp_conj,map_ofNat]

theorem phase_identity (z ξ : X) :
    (phase z ξ : ℂ) = 2 - wave z ξ - wave (-z) ξ := by
  have hh : wave z ξ * conj (wave z ξ) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,wave_norm]
    simp
  rw [wave_neg]
  change (↑(‖wave z ξ-1‖^2) : ℂ) = _
  rw [Complex.sq_norm,← Complex.mul_conj,map_sub,map_one]
  rw [sub_mul,mul_sub,hh]
  ring

theorem mixed_wave (x z ξ : X) :
    (phase z ξ:ℂ) * wave x ξ =
    2 * wave x ξ - wave (x+z) ξ - wave (x-z) ξ := by
  rw [phase_identity,sub_eq_add_neg x z,wave_add,wave_add]
  ring

theorem wave_int (hf : Integrable f) (x : X) :
    Integrable (fun ξ => wave x ξ * f ξ) := by
  have hc : Continuous (wave x) := wave_cont.comp (continuous_const.prodMk continuous_id)
  exact hf.mono (hc.aestronglyMeasurable.mul hf.1) (ae_of_all _ fun ξ =>
    by simp only [norm_mul,wave_norm,one_mul,le_refl])

theorem inverse (f : X → ℂ) (x : X) : 𝓕⁻ f x = ∫ ξ, wave x ξ * f ξ := by
  rw [Real.fourierInv_eq]
  simp_rw [wave,Circle.smul_def,smul_eq_mul,real_inner_comm _ x]

end NonLocalLib.Application.I3.Moment
