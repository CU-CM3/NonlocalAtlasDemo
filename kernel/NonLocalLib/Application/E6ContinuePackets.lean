module

public import NonLocalLib.Application.E6ContinueNormalizer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Plancherel applied to one translation difference

Each smooth compact test and its translates are Schwartz functions.
The translation rule makes the phase increment explicit.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

def complexify (φ : E → ℝ) (x : E) : ℂ := φ x

def packet (φ : E → ℝ) (ξ : E) : ℝ := ‖𝓕 (complexify φ) ξ‖ ^ 2

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem complex_smooth (hd : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (complexify φ) :=
  Complex.ofRealCLM.contDiff.comp hd

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem complex_compact (hk : HasCompactSupport φ) : HasCompactSupport (complexify φ) :=
  hk.comp_left (g := Complex.ofReal) Complex.ofReal_zero

theorem packet_cont (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Continuous (packet φ) := by
  let f := (complex_compact hk).toSchwartzMap (complex_smooth hd)
  have h : Continuous (𝓕 (f : E → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).continuous
  exact h.norm.pow 2

theorem wave_sub {u v : E → ℂ} (hu : Integrable u) (hv : Integrable v) (ξ : E) :
    𝓕 (u - v) ξ = 𝓕 u ξ - 𝓕 v ξ := by
  rw [Real.fourier_eq,Real.fourier_eq,Real.fourier_eq]
  simp only [Pi.sub_apply,smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hu)
    ((Real.fourierIntegral_convergent_iff ξ).mpr hv)

theorem wave_shift (φ : E → ℂ) (z ξ : E) :
    𝓕 (φ ∘ fun x => x + z) ξ = (fourierChar ⟪z,ξ⟫ : ℂ) * 𝓕 φ ξ := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right fourierChar
    volume (innerₗ E) φ z) ξ
  exact h

theorem increment (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (z : E) :
    Integrable (fun ξ => phase z ξ * packet φ ξ) ∧
      (∫ ξ, phase z ξ * packet φ ξ) = ∫ y, (φ (y+z) - φ y)^2 := by
  let u := complexify φ
  let v := u ∘ fun y => y + z
  have hd' : ContDiff ℝ ∞ u := complex_smooth hd
  have hv : ContDiff ℝ ∞ v := hd'.comp (contDiff_id.add contDiff_const)
  have hu' : HasCompactSupport u := complex_compact hk
  have hv' : HasCompactSupport v := hu'.comp_homeomorph (Homeomorph.addRight z)
  let f := (hv'.sub hu').toSchwartzMap (hv.sub hd')
  have he : (fun ξ => phase z ξ * packet φ ξ) = fun ξ => ‖(𝓕 f) ξ‖ ^ 2 := by
    funext ξ
    rw [SchwartzMap.fourier_coe]
    change _ = ‖𝓕 (v - u) ξ‖ ^ 2
    rw [wave_sub (hv.continuous.integrable_of_hasCompactSupport hv')
      (hd'.continuous.integrable_of_hasCompactSupport hu')]
    unfold v
    rw [wave_shift,← sub_one_mul,norm_mul,mul_pow]
    rfl
  rw [he]
  refine ⟨(memLp_two_iff_integrable_sq_norm (𝓕 f).continuous.aestronglyMeasurable).mp
    ((𝓕 f).memLp 2 (by norm_num)),?_⟩
  rw [SchwartzMap.integral_norm_sq_fourier]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change ‖(φ (y+z):ℂ) - (φ y:ℂ)‖^2 = _
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end Spectral

end NonLocalLib.Application.E6Continue
