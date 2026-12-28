module

public import NonLocalLib.Application.H3FifthTestLaw

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Equality of the independent time-change law and the mixture density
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

theorem ext_tests {X : Type*} [MeasurableSpace X] {ν ν' : Measure X}
    [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (h : ∀ φ : X → ℂ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      (∫ x, φ x ∂ν) = ∫ x, φ x ∂ν') : ν = ν' := by
  ext B hB
  have hi := h (B.indicator (fun _ => (1:ℂ))) (measurable_const.indicator hB)
    (fun x => by by_cases hx : x ∈ B <;> simp [hx])
  rw [integral_indicator_const _ hB,integral_indicator_const _ hB,
    Complex.real_smul,Complex.real_smul,mul_one,mul_one] at hi
  exact (measureReal_eq_measureReal_iff (measure_ne_top ν B)
    (measure_ne_top ν' B)).mp (Complex.ofReal_injective hi)

omit [SecondCountableTopology E] in
theorem Increments.distribution [SFinite μ] (h : Increments P A) (d : Densities μ p)
    (hd : Marginals P A μ p) (c : ClockLaw Q U g β) (hg : Stable g β κ)
    (ht : 0 < t) :
    (P.prod Q).map (process A U t) =
      μ.withDensity (fun x => ENNReal.ofReal (density g β p t x)) := by
  obtain ⟨hn,hi,_⟩ := hg.density_mass ht d
  have := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  apply ext_tests
  intro φ hm hb
  rw [integral_map (h.measurable_process c t).aemeasurable hm.aestronglyMeasurable,
    h.process_test d hd c hg ht hm hb,
    integral_withDensity_eq_integral_toReal_smul (d.density_measurable hg t).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hn x),Complex.real_smul]

-- claim: H3-t5-1@1
/-- Journal pp. 633 and 637. The independent process A(E(t)) has
density (4.7) for every positive t. This very density satisfies (5.4)
in Fourier–Laplace weak form, for every continuous additive frequency
and positive Laplace parameter. The stable law is at the unit scale
used by the printed proof. The convergence to A(E(t)) is separate. -/
theorem Increments.stochastic_kinetic [SFinite μ] [μ.IsAddRightInvariant]
    (h : Increments P A) (d : Densities μ p) (hd : Marginals P A μ p)
    (c : ClockLaw Q U g β) (hg : Stable g β 1) :
    Marginals (P.prod Q) (fun a t => process A U t a) μ (density g β p) ∧
    ∀ k : E →+ ℝ, Continuous k → ∀ s > 0,
      KineticIdentity μ p (density g β p) β s (wave k) :=
  ⟨fun _ ht => h.distribution d hd c hg ht,fun _ hk _ hs => h.kinetic d hd hg hk hs⟩

namespace Increments
#print axioms stochastic_kinetic
end Increments

end Kinetic

end NonLocalLib.Application.H3Fifth
