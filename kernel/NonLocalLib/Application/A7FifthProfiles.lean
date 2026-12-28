module

public import NonLocalLib.Application.A7FifthDecay
public import NonLocalLib.Kernel.L1Inversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The two physical representatives

Use the continuous inverse Fourier representatives. The jump orbit
solves the actual real L¹ equation. The fractional heat multiplier
solves the scalar Fourier evolution at every frequency.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Real Topology Module NonLocalLib.Kernel.Convolution
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
variable {a A b r t : ℝ} {x ξ : X}

open NonLocalLib.Kernel.L1Inversion

def wave (u : State X) := 𝓕 (complexify (⇑u))

theorem wave_bound (u : State X) (ξ : X) : ‖wave u ξ‖ ≤ ‖u‖ := by
  have hi := Real.norm_fourier_le_integral_norm (complexify (⇑u)) ξ
  simpa only [wave,complexify,Complex.norm_real,L1.norm_eq_integral_norm] using hi

def profile (p : X → ℝ) (F : X → ℂ) (t : ℝ) (ξ : X) :=
  (exp (-(p ξ * t)) : ℂ) * F ξ

def density (p : X → ℝ) (F : X → ℂ) (t : ℝ) := 𝓕⁻ (profile p F t)

def heat (a A : ℝ) (ξ : X) := A * ‖ξ‖ ^ a

theorem profile_integrable {p : X → ℝ} (hp : Measurable p) (hn : ∀ ξ, 0 ≤ p ξ)
    {F : X → ℂ} (hf : Integrable F) (ht : 0 ≤ t) :
    Integrable (profile p F t) := by
  refine hf.norm.mono' ?_ ?_
  · have hh := hf.aestronglyMeasurable
    unfold profile
    fun_prop
  filter_upwards with ξ
  rw [profile,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (hn ξ) ht)))

theorem jump_wave (h : Law J) (ht : 0 ≤ t) (u : State X) :
    wave (evolve (rate h.integrable) u t) = profile (loss J) (wave u) t := by
  funext ξ
  rw [wave,coefficient_real h.integrable u ht ξ,h.transform,profile,Complex.ofReal_exp]
  simp only [wave]
  congr 2
  push_cast
  ring

theorem jump_ae (h : Law J) (ht : 0 ≤ t) {u : State X} (hu : Integrable (wave u)) :
    density (loss J) (wave u) t =ᵐ[volume] complexify (⇑(evolve (rate h.integrable) u t)) := by
  have hg := profile_integrable h.continuous.measurable h.loss_nonneg hu ht
  rw [← jump_wave h ht] at hg
  rw [density,← jump_wave h ht]
  exact representative (embed_integrable (L1.integrable_coeFn _)) hg

#print axioms jump_ae

end NonLocalLib.Application.A7.Fifth
