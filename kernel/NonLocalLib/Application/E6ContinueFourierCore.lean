module

public import NonLocalLib.Application.E6ContinueJumpCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The Sobolev Fourier embedding

The weight is the positive square root of |ω|^σ for the angular
frequency ω = 2πξ. The closure of the image of real compact smooth
tests in complex L² is viewed as a real Hilbert space.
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

variable [Nontrivial E]

abbrev Waves (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :=
  Lp ℂ 2 (volume : Measure E)

def weighted (σ : ℝ) (φ : E → ℝ) (ξ : E) : ℂ :=
  Real.sqrt ((2 * π * ‖ξ‖)^σ) • 𝓕 (complexify φ) ξ

omit [Nontrivial E] in
theorem weighted_sq (σ : ℝ) (φ : E → ℝ) (ξ : E) :
    ‖weighted σ φ ξ‖^2 = spectral σ φ ξ := by
  have hp : 0 ≤ (2 * π * ‖ξ‖)^σ := Real.rpow_nonneg (by positivity) _
  rw [weighted,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hp]
  rfl

omit [Nontrivial E] in
theorem weighted_cont (hσ : 0 < σ) (f : tests E) :
    Continuous (weighted σ f.val) := by
  let g := (complex_compact f.property.2).toSchwartzMap (complex_smooth f.property.1)
  have hg : Continuous (𝓕 (g : E → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 g).continuous
  exact ((continuous_rpow_const hσ.le).comp
    (continuous_const.mul continuous_norm)).sqrt.smul hg

theorem weighted_mem (hσ : σ ∈ Ioo (0:ℝ) 2) (f : tests E) :
    MemLp (weighted σ f.val) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (weighted_cont hσ.1 f).aestronglyMeasurable]
  simp only [weighted_sq]
  exact (energy_eq hσ (difference_lift hσ f) f.property.1 f.property.2).1

omit [Nontrivial E] in
theorem test_int (f : tests E) : Integrable (complexify f.val) :=
  (complex_smooth f.property.1).continuous.integrable_of_hasCompactSupport
    (complex_compact f.property.2)

omit [Nontrivial E] in
theorem weighted_add (σ : ℝ) (f g : tests E) (ξ : E) :
    weighted σ (f+g).val ξ = weighted σ f.val ξ + weighted σ g.val ξ := by
  have he : complexify (f+g).val = complexify f.val + complexify g.val := by
    funext x
    exact Complex.ofReal_add _ _
  simp only [weighted,he,Real.fourier_eq,Pi.add_apply,smul_add]
  rw [integral_add ((Real.fourierIntegral_convergent_iff ξ).mpr (test_int f))
    ((Real.fourierIntegral_convergent_iff ξ).mpr (test_int g)),smul_add]

omit [Nontrivial E] in
theorem weighted_scale (σ : ℝ) (r : ℝ) (f : tests E) (ξ : E) :
    weighted σ (r • f).val ξ = r • weighted σ f.val ξ := by
  have he : complexify (r • f).val = r • complexify f.val := by
    funext x
    exact map_smul Complex.ofRealCLM _ _
  simp only [weighted,he,Real.fourier_eq,Pi.smul_apply,Circle.smul_def]
  rw [smul_comm r,← integral_smul]
  simp only [smul_comm _ r]
  rw [integral_smul,integral_smul]

def fourierMap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) : tests E →ₗ[ℝ] Waves E where
  toFun f := (weighted_mem hσ f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(weighted_mem hσ (f+g)).coeFn_toLp,
      Lp.coeFn_add ((weighted_mem hσ f).toLp _) ((weighted_mem hσ g).toLp _),
      (weighted_mem hσ f).coeFn_toLp,(weighted_mem hσ g).coeFn_toLp] with ξ h h' hf hg
    rw [h,h',Pi.add_apply,hf,hg,weighted_add]
  map_smul' r f := by
    rw [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [(weighted_mem hσ (r • f)).coeFn_toLp,
      Lp.coeFn_smul r ((weighted_mem hσ f).toLp _),
      (weighted_mem hσ f).coeFn_toLp] with ξ h h' hf
    rw [h,h',Pi.smul_apply,hf,weighted_scale]

theorem calibration (hσ : σ ∈ Ioo (0:ℝ) 2) (f : tests E) :
    ‖fourierMap E hσ f‖ = ‖spatial E hσ f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hG := (energy_eq hσ (difference_lift hσ f) f.property.1 f.property.2).2
  change _ = ‖difference hσ f‖^2
  rw [hG,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  have he : ⇑(fourierMap E hσ f) =ᵐ[volume] weighted σ f.val :=
    (weighted_mem hσ f).coeFn_toLp
  filter_upwards [he] with ξ hξ
  rw [real_inner_self_eq_norm_sq,hξ,weighted_sq]

#print axioms calibration

end Spectral

end NonLocalLib.Application.E6Continue
