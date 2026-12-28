module

public import NonLocalLib.Application.H3FifthDualDilation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Continuity and positivity of the real exponent from the spatial law
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}

open Function
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → ℝ → E} {k : E →+ ℝ} {μ : Measure E}
    {p : ℝ → E → ℝ}
open NonLocalLib.Kernel.InverseClock NonLocalLib.Kernel.RandomTime Orbit
variable {U : W → ℝ → ℝ}
variable {V : Type*} {χ : V → (E →+ ℝ)} {ψ : V → ℂ}
variable [NormedSpace ℝ E] [LocallyCompactSpace E] [μ.IsAddHaarMeasure] [μ.InnerRegular]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ E] [LocallyCompactSpace E] [SecondCountableTopology E] [NormedSpace ℝ V] in
theorem Increments.frequency_continuous (h : Increments P A)
    (hs : ∀ v, Continuous (χ v)) (hf : ∀ x, Continuous (fun v => χ v x)) :
    Continuous (fun v => fourierTime P A (χ v) 1) := by
  have hm (v : V) : Continuous (wave (χ v)) := by
    have := hs v
    unfold wave
    fun_prop
  have hv (x : E) : Continuous (fun v => wave (χ v) x) := by
    have := hf x
    unfold wave
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun w =>
      ((hm w).measurable.comp (h.coordinates (max 1 0))).aestronglyMeasurable)
    (Eventually.of_forall fun w => Eventually.of_forall fun ω =>
      (wave_norm (χ w) (A ω (max 1 0))).le) (integrable_const _)
  exact Eventually.of_forall fun ω => (hv (A ω (max 1 0))).tendsto v

omit [SecondCountableTopology E] in
theorem Increments.frequency_strict (h : Increments P A) (hd : Marginals P A μ p)
    (hk : Continuous k) (hn : k ≠ 0) : ‖fourierTime P A k 1‖ < 1 := by
  have hm : Continuous (wave k) := by unfold wave; fun_prop
  have ha : P.map (fun ω => A ω 1) ≪ μ := by
    rw [hd 1 one_pos]
    exact withDensity_absolutelyContinuous _ _
  have : IsProbabilityMeasure (P.map (fun ω => A ω 1)) :=
    (Measure.isProbabilityMeasure_map_iff (h.coordinates 1).aemeasurable).mpr inferInstance
  rw [fourierTime,max_eq_left zero_le_one,
    ← integral_map (h.coordinates 1).aemeasurable hm.aestronglyMeasurable]
  exact strict_wave hk hn ha

omit [SecondCountableTopology E] in
theorem DualDilation.real_scales (o : DualDilation P A χ) (h : Increments P A)
    (hd : Marginals P A μ p) (hs : Exponents P A χ ψ) :
    Scales (fun v => (ψ v).re) := by
  have he (v : V) : ‖fourierTime P A (χ v) 1‖ = exp (-(ψ v).re) := by
    rw [hs v 1 one_pos,Complex.ofReal_one,mul_one,Complex.norm_exp,Complex.neg_re]
  constructor
  · have hp (v : V) : ‖fourierTime P A (χ v) 1‖ ≠ 0 := by
      rw [he]
      exact (exp_pos _).ne'
    have hc : Continuous (fun v => -Real.log ‖fourierTime P A (χ v) 1‖) :=
      (((h.frequency_continuous o.spatial o.frequency).norm.log hp).neg)
    simpa only [he,Real.log_exp,neg_neg] using hc
  · intro v hv
    have hl := h.frequency_strict hd (o.spatial v) (o.nonzero v hv)
    rw [he,Real.exp_lt_one_iff] at hl
    linarith
  intro r hr
  obtain ⟨T,hT⟩ := o.exponents h hs hr
  refine ⟨T,fun v => ?_⟩
  simp only [hT,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

#print axioms DualDilation.real_scales

end Kinetic

end NonLocalLib.Application.H3Fifth
