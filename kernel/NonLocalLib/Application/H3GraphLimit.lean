module

public import NonLocalLib.Application.H3ClockEvents
import Mathlib.Tactic.Positivity

/-!
# H3 · Random waiting times in the completed-graph topology

The independent product realizes the joint input law. The theorem
includes the true last renewal index, matrix scaling, graph events,
functional convergence (4.4) and the whole joint mixture (4.5).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Jump

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open ProbabilityTheory Spatial LimitWalk Stopping
open Skorokhod
open IndependentLimits Clock Payoff
open InverseClock Renewal

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

variable {N : ℝ → ℕ} {u : ℕ → ℝ} {s t h : ℝ}

variable {K : ℝ → E →L[ℝ] E} [SecondCountableTopology (E →L[ℝ] E)]

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b : ℕ → ℝ} {q : ℝ → ℝ} {c β : ℝ}

-- claim: H3-t4-2@1
/-- Theorem 4.2 on pp. 631–632. Starting with the Section 2 attraction
conditions and the inverse normalizer in (3.6), the continuous-time
random walk converges in the strong M1 topology to A(E(t)). The
mixture uses the joint law of the clock, without factoring its
coordinates or assuming a density. -/
theorem renewal_m1 (p : Attraction P Q Y B K A) (hi : Free Q A)
    (w : Attracted R L J b U) (d : Law L U β) (hf : Free L U)
    (hk : Tendsto (fun r => normal b (q r)*r) atTop (𝓝 1)) :
    (∀ᵐ g ∂R, ∀ t ≥ 0, IsGreatest {n | totals J g n ≤ t} (renewals J g t)) ∧
    (∀ y > 0, Tendsto (fun r => Matrix.quotient B (q (r*y)) (q r)) atTop (𝓝 (K (y^β)))) ∧
    (∀ c > 0, ∀ v, IsCadlag (trials B Y q J c v)) ∧
    (∀ᵐ v ∂Q.prod L, IsCadlag (motion A U v)) ∧
    (∀ C, ClosedM C → NullMeasurableSet (motion A U ⁻¹' C) (Q.prod L) ∧
      ∀ c > 0, MeasurableSet (trials B Y q J c ⁻¹' C)) ∧
    Weak ClosedM (P.prod R) (trials B Y q J) atTop (Q.prod L) (motion A U) ∧
    Mixture Q L A U := by
  have hm := (renewal_scaling w d (hf Unit) (hf Unit) hk (fun _ => 0) (fun _ => le_rfl)).2.1
  refine ⟨hm,fun _ hy => composed_scale p w d hf hk hy,
    fun _ hc => trials_regular Y B q J hc,motion_regular p.paths d,
    fun _ hC => ⟨motion_measurable p.paths p.eval d hC,
      fun _ hc => trials_measurable p.meas w.measure hc hC⟩,?_,mixture p.paths p.eval d⟩
  exact strong_limit ((eventually_gt_atTop 0).mono fun _ hc => trials_regular Y B q J hc)
    (random_j1 p hi w d hf hk)

#print axioms renewal_m1

end NonLocalLib.Application.H3.Jump
