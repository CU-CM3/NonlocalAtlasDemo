module

public import NonLocalLib.Application.H3OrbitDecay
public import NonLocalLib.Application.H3ConvolutionPowers
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# H3 · Symbols for an independent random time

Separate the spatial and temporal factors by conditioning at the
actual random time. The real symbol is strictly positive at nonzero
frequencies by fullness alone.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Projection

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open Kinetic Orbit ProbabilityTheory
open MixtureOrbit Real

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {β t : ℝ}

variable [FiniteDimensional ℝ E] {Y : W → ℝ} {ψ : Freq E → ℂ}

def observed (A : Ω → ℝ → E) (Y : W → ℝ) (a : Ω × W) := A a.1 (Y a.2)

namespace Motion
variable (h : Motion P A)
include h

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem measurable (hy : Measurable Y) : Measurable (observed A Y) :=
  (Change.joint h.paths h.coordinates).comp (measurable_fst.prodMk (hy.comp measurable_snd))

theorem symbols : ∃ ψ : Freq E → ℂ,
    Exponents P A coord ψ ∧ Scales (fun v => (ψ v).re) := by
  choose ψ hψ using fun v => h.exponential (h.dual.spatial v)
  have hs : Exponents P A coord ψ := hψ
  have he (v : Freq E) : ‖fourierTime P A (coord v) 1‖ = exp (-(ψ v).re) := by
    rw [hs v 1 one_pos,Complex.ofReal_one,mul_one,Complex.norm_exp,Complex.neg_re]
  refine ⟨ψ,hs,?_,fun v hv => h.strict hv (hs v),?_⟩
  · have hp (v : Freq E) : ‖fourierTime P A (coord v) 1‖ ≠ 0 := by
      rw [he]
      exact (exp_pos _).ne'
    have hc : Continuous (fun v => -Real.log ‖fourierTime P A (coord v) 1‖) :=
      (((h.frequency_continuous h.dual.spatial h.dual.frequency).norm.log hp).neg)
    simpa only [he,Real.log_exp,neg_neg] using hc
  intro r hr
  obtain ⟨T,hT⟩ := h.dual.exponents h.toIncrements hs hr
  refine ⟨T,fun v => ?_⟩
  simp only [hT,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

omit [FiniteDimensional ℝ E] in
theorem mixture (hy : Measurable Y) (hp : ∀ᵐ w ∂Q, 0 < Y w)
    (hs : Exponents P A coord ψ) (v : Freq E) :
    symbol ((P.prod Q).map (observed A Y)) v = mix Q Y (ψ v) 1 := by
  have hm := (wave_cont v).measurable
  have hi : Integrable (fun a => wave (coord v) (observed A Y a)) (P.prod Q) :=
    (integrable_const (1:ℝ)).mono' (hm.comp (h.measurable hy)).aestronglyMeasurable
      (Eventually.of_forall fun _ => (wave_norm _ _).le)
  rw [symbol,integral_map (h.measurable hy).aemeasurable hm.aestronglyMeasurable,
    integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [hp] with w hw
  have e := hs v _ hw
  rw [fourierTime,max_eq_left hw.le,neg_mul] at e
  rw [MixtureOrbit.mode,Complex.ofReal_one,mul_one]
  exact e

omit [FiniteDimensional ℝ E] in
theorem continuous (hy : Measurable Y) :
    Continuous (symbol ((P.prod Q).map (observed A Y))) := by
  let μ := (P.prod Q).map (observed A Y)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (h.measurable hy).aemeasurable).mpr inferInstance
  have hv (x : E) : Continuous (fun v : Freq E => wave (coord v) x) := by
    have := h.dual.frequency x
    unfold wave
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun w => (wave_cont w).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => (wave_norm _ _).le)
    (integrable_const (μ := μ) _)
  exact Eventually.of_forall fun x => (hv x).tendsto v

#print axioms symbols
#print axioms mixture
end Motion

end NonLocalLib.Application.H3.Projection
