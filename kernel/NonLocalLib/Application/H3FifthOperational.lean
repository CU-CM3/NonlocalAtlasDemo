module

public import NonLocalLib.Application.H3FifthIncrementProduct

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The kinetic equation from increments and operational densities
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

/-- The operational-time spatial laws have Lebesgue densities in the
Euclidean specialization. -/
def Marginals (P : Measure Ω) (A : Ω → ℝ → E) (μ : Measure E) (p : ℝ → E → ℝ) :=
  ∀ r > 0, P.map (fun ω => A ω r) = μ.withDensity (fun x => ENNReal.ofReal (p r x))

omit [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] in
theorem Marginals.integrate (h : Increments P A) (d : Densities μ p)
    (hd : Marginals P A μ p) {φ : E → ℂ} (hm : Measurable φ) (hr : 0 < r) :
    (∫ ω, φ (A ω r) ∂P) = spectral μ φ (p r) := by
  have hp : Measurable (p r) := d.measurable.comp (measurable_const.prodMk measurable_id)
  rw [← integral_map (h.coordinates r).aemeasurable hm.aestronglyMeasurable,hd r hr,
    integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (d.positive r hr x),Complex.real_smul]

theorem Increments.mode (h : Increments P A) (d : Densities μ p)
    (hd : Marginals P A μ p) (hk : Continuous k) :
    ∃ z : ℂ, Mode μ p (wave k) z := by
  obtain ⟨z,hz⟩ := h.exponential hk
  refine ⟨z,wave_mode hk.measurable ?_⟩
  intro r hr
  have hm : Continuous (wave k) := by unfold wave; fun_prop
  rw [← hz r hr,fourierTime,max_eq_left hr.le,hd.integrate h d hm.measurable hr]

-- claim: H3-t5-1@1
/-- Journal pp. 625, 633 and 636–637. The transformed weak form of
(5.4) for (4.7) at every positive Laplace argument and every Fourier
wave follows from stationary independent increments, paths, and the
marginal densities. No characteristic exponent is supplied as input.
As on p. 637 the waiting-time stable density has unit scale. -/
theorem Increments.kinetic [SFinite μ] [μ.IsAddRightInvariant]
    (h : Increments P A) (d : Densities μ p) (hd : Marginals P A μ p)
    (hg : Stable g β 1) (hk : Continuous k) (hs : 0 < s) :
    KineticIdentity μ p (density g β p) β s (wave k) := by
  obtain ⟨z,hz⟩ := h.mode d hd hk
  exact hg.weak_kinetic d hs hk.measurable hz.symbol

namespace Increments
#print axioms kinetic
end Increments

end Kinetic

end NonLocalLib.Application.H3Fifth
