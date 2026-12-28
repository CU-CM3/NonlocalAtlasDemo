module

public import NonLocalLib.Application.H3ClockCoefficient
public import NonLocalLib.Application.H3GraphLimit
public import NonLocalLib.Application.H3UniqueScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · Distribution of the inverse-clock solution

Connect the almost-surely regular clock of Section 2 to the
pointwise version used for conditioning. No all-path assumption or
Laplace scale needs to be supplied along with the marginal density.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Resolvent

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth Kinetic
open Real Function ProbabilityTheory ShiftResolvent
open InverseClock IndependentLimits Clock PositiveTransform Orbit

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {μ : Measure E} {p : ℝ → E → ℝ}
    {φ : E → ℂ} {g : ℝ → ℝ} {β κ s t r a : ℝ}

theorem clock_law (d : UnitDensity Q U g) (c : Law Q U β) :
    ∃ V, ClockLaw Q V g β ∧ U =ᵐ[Q] V := by
  obtain ⟨V,hp,hu,he⟩ := Dependence.modification c.valid c.eval
  have ha (t : ℝ) : (fun w => U w t) =ᵐ[Q] (fun w => V w t) :=
    he.mono fun _ h => congrFun h _
  refine ⟨V,⟨hp,hu,?_,(Measure.map_congr (ha 1).symm).trans d.law⟩,he⟩
  intro r hr
  rw [← Measure.map_congr (ha r),(c.at_time hr).map_eq]
  apply Measure.map_congr
  filter_upwards [ha 1] with w hw
  simp only [rootTime,one_div,hw]

omit [SecondCountableTopology E] in
theorem distribution [SFinite μ] (m : Increments P A) (d : Densities μ p)
    (hd : Marginals P A μ p) (c : Law Q U β) (h : Separated Unit Q U)
    (hg : UnitDensity Q U g) :
    Marginals (P.prod Q) (Jump.motion A U) μ (density g β p) := by
  obtain ⟨V,hV,he⟩ := clock_law hg c
  intro t ht
  have hv : (fun a => Jump.motion A U a t) =ᵐ[P.prod Q] process A V t := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae he] with v hv
    rw [Jump.motion,process,show U v.2 = V v.2 from hv]
  rw [Measure.map_congr hv]
  exact m.distribution d hd hV (hg.stable c h) ht

variable [SFinite μ] [μ.IsAddRightInvariant] [NullSingletonClass μ]

theorem stochastic (m : Increments P A) (d : Densities μ p)
    (hd : Marginals P A μ p) (c : Law Q U β) (h : Separated Unit Q U)
    (hg : UnitDensity Q U g) :
    Marginals (P.prod Q) (Jump.motion A U) μ (density g β p) ∧
      (∀ a, Equation μ p (density g β p) β a ↔ a = (clockScale Q U)⁻¹) ∧
      (Equation μ p (density g β p) β 1 ↔ clockScale Q U = 1) := by
  have hh := coefficient m d hd (hg.stable c h)
  exact ⟨distribution m d hd c h hg,hh,by rw [hh,eq_comm,inv_eq_one]⟩

#print axioms stochastic

end NonLocalLib.Application.H3.Resolvent
