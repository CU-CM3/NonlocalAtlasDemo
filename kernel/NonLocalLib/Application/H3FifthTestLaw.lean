module

public import NonLocalLib.Application.H3FifthClockTest

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · A bounded payoff of the spatial process at the inverse time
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

/-- The limiting process in Theorem 4.2, on the independent product space. -/
def process (A : Ω → ℝ → E) (U : W → ℝ → ℝ) (t : ℝ) (a : Ω × W) :=
  A a.1 (inverse (U a.2) t)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SecondCountableTopology E] in
theorem Increments.measurable_process (h : Increments P A) (c : ClockLaw Q U g β) (t : ℝ) :
    Measurable (process A U t) :=
  (Change.joint h.paths h.coordinates).comp (measurable_fst.prodMk
    ((inverse_measurable c.paths c.coordinates t).comp measurable_snd))

omit [SecondCountableTopology E] in
theorem Increments.condition (h : Increments P A) (c : ClockLaw Q U g β) (hg : Stable g β κ)
    (ht : 0 < t) {φ : E → ℂ} (hm : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    (∫ a, φ (process A U t a) ∂P.prod Q) =
      ∫ y in Ioi (0:ℝ), (mixing g β y t : ℂ) * (∫ ω, φ (A ω y) ∂P) := by
  have hi : Integrable (fun a => φ (process A U t a)) (P.prod Q) :=
    (integrable_const (1:ℝ)).mono'
      (hm.comp (h.measurable_process c t)).aestronglyMeasurable
      (Eventually.of_forall fun a => hb _)
  have hm' : Measurable (fun y => ∫ ω, φ (A ω y) ∂P) :=
    ((hm.comp (Change.joint h.paths h.coordinates)).stronglyMeasurable.integral_prod_left'
      (μ := P)).measurable
  rw [integral_prod_symm _ hi]
  exact c.test hg ht hm'

omit [SecondCountableTopology E] in
-- claim: H3-t5-1@1
/-- Journal pp. 633 and 637, (4.6) and (4.7). The law of the
independent time change and the stated spatial density act identically
on every measurable complex test of modulus at most one. The inverse
time law is derived from stable scaling and the first-passage definition. -/
theorem Increments.process_test [SFinite μ] (h : Increments P A) (d : Densities μ p)
    (hd : Marginals P A μ p) (c : ClockLaw Q U g β) (hg : Stable g β κ)
    (ht : 0 < t) {φ : E → ℂ} (hm : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    (∫ a, φ (process A U t a) ∂P.prod Q) = spectral μ φ (density g β p t) := by
  rw [h.condition c hg ht hm hb,hg.test_density ht d hm hb]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [hd.integrate h d hm hy]

namespace Increments
#print axioms process_test
end Increments

end Kinetic

end NonLocalLib.Application.H3Fifth
