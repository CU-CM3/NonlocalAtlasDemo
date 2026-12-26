module

public import NonLocalLib.Application.E5HarmonicModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Horizontal Parseval identity

We use complex Fourier coefficients of real compact test functions.
Inner products governing the weak equation are real.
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

theorem inner_int {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f g : A → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => ⟪f z,g z⟫) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hg.toLp _)).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem schwartz_int (f g : SchwartzMap E ℂ) :
    Integrable (fun ξ => ⟪f ξ,g ξ⟫) :=
  inner_int (f.memLp 2 (by norm_num)) (g.memLp 2 (by norm_num))

theorem real_parseval (f g : SchwartzMap E ℂ) :
    (∫ ξ, ⟪(𝓕 f) ξ,(𝓕 g) ξ⟫) = (∫ x, ⟪f x,g x⟫) := by
  have h₁ (u v : SchwartzMap E ℂ) :
      Integrable (fun z => inner ℂ (u z) (v z)) := by
    have hu := u.memLp 2 (by norm_num) volume
    have hv := v.memLp 2 (by norm_num) volume
    apply (L2.integrable_inner (𝕜 := ℂ) (hu.toLp _) (hv.toLp _)).congr
    filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have h₂ (u v : SchwartzMap E ℂ) :
      (∫ x, ⟪u x,v x⟫) = RCLike.re (∫ x, inner ℂ (u x) (v x)) := by
    rw [← integral_re (h₁ u v)]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => real_inner_eq_re_inner ℂ _ _
  rw [h₂,h₂,SchwartzMap.integral_inner_fourier_fourier]

theorem coe_inner (x y : ℝ) : ⟪(x:ℂ),(y:ℂ)⟫ = x*y := by
  have h : ⟪(x:ℂ),(y:ℂ)⟫ = ((y:ℂ)*conj (x:ℂ)).re := real_inner_eq_re_inner ℂ _ _
  simp [h,mul_comm]

theorem horizontal (u v : tests E) :
    (∫ ξ, ⟪spectrum u ξ,spectrum v ξ⟫) = (∫ x, u.val x*v.val x) := by
  rw [spectrum_eq,spectrum_eq,real_parseval]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => coe_inner _ _

open LineDeriv

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem packet_derivative (u : tests E) (w x : E) :
    (∂_{w} (packet u)) x = (fderiv ℝ u.val x w : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (Complex.ofRealCLM ∘ u.val) x w = _
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt
    (u.property.1.differentiable (by norm_num) x),Complex.ofRealCLM.fderiv]
  rfl

theorem mode_derivative (u : tests E) (w ξ : E) :
    (𝓕 (∂_{w} (packet u))) ξ =
      (2 * π * ⟪ξ,w⟫ : ℝ) • (Complex.I * spectrum u ξ) := by
  have hc : (inner ℝ · w).HasTemperateGrowth := ((innerSL ℝ).flip w).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq,spectrum_eq]
  simp only [smul_apply,SchwartzMap.smulLeftCLM_apply_apply hc,
    smul_eq_mul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end NonLocalLib.Application.E5Harmonic
