module

public import NonLocalLib.Application.E5HarmonicHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Horizontal frequencies and test profiles

The residual of a separated test lies in L² of frequency and height.
Coordinates in frequency correspond to the Fourier convention with 2π.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Harmonic
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

def rate (ξ : E) := 2 * π * ‖ξ‖

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem rate_nn (ξ : E) : 0 ≤ rate ξ := by unfold rate; positivity

def spectrum (f : tests E) := 𝓕 (complexify f.val)

def packet (f : tests E) :=
  (complex_compact f.property.2).toSchwartzMap (complex_smooth f.property.1)

theorem spectrum_eq (f : tests E) : spectrum f = ⇑(𝓕 (packet f) : SchwartzMap E ℂ) := by
  rw [SchwartzMap.fourier_coe]
  rfl

theorem spectrum_ct (f : tests E) : Continuous (spectrum f) := by
  rw [spectrum_eq]
  exact (𝓕 (packet f)).continuous

theorem spectral_int (f : tests E) : Integrable (fun ξ => ‖spectrum f ξ‖^2) := by
  rw [spectrum_eq]
  exact (memLp_two_iff_integrable_sq_norm (𝓕 (packet f)).continuous.aestronglyMeasurable).mp
    ((𝓕 (packet f)).memLp 2 (by norm_num))

theorem spectral_rate (f : tests E) :
    Integrable (fun ξ => (rate ξ)^2 * ‖spectrum f ξ‖^2) := by
  rw [spectrum_eq]
  let F := 𝓕 (packet f)
  let C := (SchwartzMap.seminorm ℝ 0 0) F
  have hi := (F.integrable_pow_mul volume 2).const_mul ((2*π)^2 * C)
  apply hi.mono'
  · exact (((continuous_const (y := 2*π)).mul continuous_norm).pow 2 |>.mul
      (F.continuous.norm.pow 2)).aestronglyMeasurable
  refine Eventually.of_forall fun ξ => ?_
  rw [Real.norm_of_nonneg (by positivity),rate]
  have h := F.norm_le_seminorm ℝ ξ
  calc
    _ = (2 * π)^2 * ‖F ξ‖ * (‖ξ‖^2 * ‖F ξ‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _))
      (by positivity)

abbrev cylinder (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :=
  (volume : Measure E).prod vertical

abbrev Modes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :=
  Lp ℂ 2 (cylinder E)

def probe (p : Height) (f : tests E) (z : E × ℝ) :=
  p.residual (rate z.1) z.2 • spectrum f z.1

theorem probe_mem (p : Height) (f : tests E) : MemLp (probe p f) 2 (cylinder E) := by
  have hc : Continuous (probe p f) := by
    have h₁ := p.smooth.continuous_deriv le_rfl
    have h₂ := p.smooth.continuous
    have h₃ := spectrum_ct f
    unfold probe Height.residual rate
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have h := ((spectral_int f).mul_prod p.deriv_int).add ((spectral_rate f).mul_prod p.int)
  apply (h.const_mul 2).mono' (hc.norm.pow 2).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),probe,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Pi.add_apply]
  unfold Height.residual
  nlinarith only [sq_nonneg
    ((deriv p.val z.2 - rate z.1 * p.val z.2) * ‖spectrum f z.1‖)]

def mode (p : Height) (f : tests E) : Modes E := (probe_mem p f).toLp _

theorem mode_rep (p : Height) (f : tests E) : ⇑(mode p f) =ᵐ[cylinder E] probe p f :=
  (probe_mem p f).coeFn_toLp

end NonLocalLib.Application.E5Harmonic
