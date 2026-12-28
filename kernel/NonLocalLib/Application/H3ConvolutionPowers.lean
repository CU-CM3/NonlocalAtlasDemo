module

public import NonLocalLib.Application.H3Projection
public import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.Tactic.Ring

/-!
# H3 · Operator stability with centering implies a modulus identity

Represent convolution powers by a semigroup starting at the point
mass at zero. Only continuity of its scalar Fourier tests is used.
Translations are retained until the final modulus is taken.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Projection

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open Kinetic Orbit ProbabilityTheory
open scoped MeasureTheory

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {β t : ℝ}

def symbol (μ : Measure E) (v : Freq E) := ∫ x, wave (coord v) x ∂μ

/-- Convolution powers at positive times are affine images of the
unit law. The powers may have nonzero centering, and no formula for
the linear equivalences is assumed. -/
def OperatorStable (μ : Measure E) : Prop :=
  ∃ ν : ℝ → Measure E,
    (∀ t ≥ 0, IsProbabilityMeasure (ν t)) ∧ ν 0 = Measure.dirac 0 ∧ ν 1 = μ ∧
    (∀ s ≥ 0, ∀ t ≥ 0, ν (s+t) = (ν s).conv (ν t)) ∧
    (∀ v, Continuous (fun t => symbol (ν (max t 0)) v)) ∧
    (∀ t > 0, ∃ (R : E ≃L[ℝ] E) (a : E), ν t = μ.map (fun x => R x + a))

omit [MeasurableSpace E] [BorelSpace E] in
theorem wave_cont (v : Freq E) : Continuous (wave (coord v)) := by
  have : Continuous (coord v) := v.continuous
  unfold wave
  fun_prop

variable {μ : Measure E}

theorem OperatorStable.modulus [SecondCountableTopology E] (h : OperatorStable μ) :
    ModulusLaw (symbol μ) := by
  obtain ⟨ν,hp,h₀,h₁,hconv,hcont,hpow⟩ := h
  intro r hr
  obtain ⟨R,a,hR⟩ := hpow r hr
  refine ⟨transpose R,fun v => ?_⟩
  have ha : MultiplicativeTime (fun t => symbol (ν (max t 0)) v) := by
    refine ⟨hcont v,?_,?_⟩
    · simp [h₀,symbol,wave_zero]
    intro s hs t ht
    have := hp s hs
    have := hp t ht
    simp only [max_eq_left hs,max_eq_left ht,max_eq_left (add_nonneg hs ht),symbol,hconv s hs t ht]
    have hi : Integrable (wave (coord v)) ((ν s).conv (ν t)) := by
      rw [← hconv _ hs _ ht]
      have := hp (s+t) (add_nonneg hs ht)
      exact (integrable_const (1:ℝ)).mono' (wave_cont v).aestronglyMeasurable
        (Eventually.of_forall fun _ => (wave_norm _ _).le)
    rw [integral_conv hi]
    simp only [wave_add,integral_const_mul,integral_mul_const]
  obtain ⟨z,hz⟩ := ha.exponential
  have hu := hz 1 one_pos
  rw [max_eq_left zero_le_one,h₁,Complex.ofReal_one,mul_one] at hu
  have he : symbol (ν r) v = symbol μ (transpose R v)*wave (coord v) a := by
    rw [hR,symbol,symbol,integral_map
      (show AEMeasurable (fun x => R x + a) μ from (R.continuous.add continuous_const).measurable.aemeasurable)
      (wave_cont v).aestronglyMeasurable,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    rw [wave_add]
    rfl
  have e := hz r hr
  rw [max_eq_left hr.le,he] at e
  rw [← mul_one ‖symbol μ (transpose R v)‖,← wave_norm (coord v) a,← norm_mul,e,hu,
    Complex.norm_exp,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Real.exp_mul]

#print axioms OperatorStable.modulus

end NonLocalLib.Application.H3.Projection
