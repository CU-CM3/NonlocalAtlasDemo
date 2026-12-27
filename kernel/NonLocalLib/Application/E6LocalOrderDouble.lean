module

public import NonLocalLib.Application.E6LocalOrderNear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common limit from successive approximation of one sequence by another
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E] {P Q : Energy (bond E σ)}
    {J : Resolver (volume : Measure E)} {R : ℕ → Resolver (volume : Measure E)}
    {x y : bounded (volume : Measure E)}

variable {u : bounded (volume : Measure E)}

variable {F : ℕ → Flow (bounded (volume : Measure E))} {t τ : ℝ≥0} {τs : ℕ → ℝ≥0}
    {f g : State E} {fs : ℕ → State E}

theorem common_limit {X : Type*} [Nonempty X] [MetricSpace X] [CompleteSpace X] {P Q : ℕ → X}
    (h : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ᶠ n in atTop, dist (P n) (Q i) < ε) :
    Tendsto P atTop (𝓝 (limUnder atTop Q)) ∧ Tendsto Q atTop (𝓝 (limUnder atTop Q)) := by
  have hc : CauchySeq Q := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h _ (half_pos he))
    refine ⟨N,?_⟩
    intro i hi j hj
    obtain ⟨n,h₁,h₂⟩ := ((hN i hi).and (hN j hj)).exists
    apply (dist_triangle _ (P n) _).trans_lt
    rw [dist_comm (Q i)]
    exact (add_lt_add h₁ h₂).trans_eq (add_halves _)
  have hq := tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)
  refine ⟨Metric.tendsto_nhds.mpr ?_,hq⟩
  intro ε he
  obtain ⟨i,hi,hj⟩ := ((h _ (half_pos he)).and (Metric.tendsto_nhds.mp hq _ (half_pos he))).exists
  filter_upwards [hi] with n hn
  exact (dist_triangle _ (Q i) _).trans_lt ((add_lt_add hn hj).trans_eq (add_halves _))

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
