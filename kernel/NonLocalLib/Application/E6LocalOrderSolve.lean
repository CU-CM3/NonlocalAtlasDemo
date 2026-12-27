module

public import NonLocalLib.Application.E6LocalOrderUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resolvent for bounded data characterized by the classical Laplacian on tests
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
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E] {P Q : Energy (bond E σ)}
    {J : Resolver (volume : Measure E)} {R : ℕ → Resolver (volume : Measure E)}
    {x y : bounded (volume : Measure E)}

variable {u : bounded (volume : Measure E)}

omit [Nontrivial E] in
theorem LocalStep.to_bounded (t : LocalStep m h w f) :
    ∃ y : bounded (volume : Measure E), LocalStep m h y.val f := by
  let z := t.finite.toL1 w
  have he : (z : E → ℝ) =ᵐ[volume] w := t.finite.coeFn_toL1
  obtain ⟨B,hB,hb⟩ := t.cap
  have hz : ∀ᵐ x, |z x| ≤ B := by
    filter_upwards [he,hb] with x hx hy
    rwa [hx]
  have hmem : z ∈ bounded volume :=
    memLp_top_of_bound (Lp.stronglyMeasurable _).aestronglyMeasurable B hz
  refine ⟨⟨z,hmem⟩,L1.integrable_coeFn z,(Lp.stronglyMeasurable z).measurable,⟨B,hB,hz⟩,?_⟩
  intro φ hd hk
  have h₁ : E5Tests.dual volume z φ = E5Tests.dual volume w φ :=
    integral_congr_ae (he.mono fun _ hx => congrArg (· * _) hx)
  have h₂ : localTest (pressure m ∘ z) φ = localTest (pressure m ∘ w) φ := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [Function.comp_apply,hx]
  rw [h₁,h₂]
  exact t.equation _ hd hk

def localJ (m : ℝ) : Resolver (volume : Measure E) := fun h u =>
  if e : ∃ y : bounded (volume : Measure E), LocalStep m h y.val u.val then
    e.choose else u

theorem Approach.stationary (a : Approach m h M S H R)
    (u : bounded (volume : Measure E)) : LocalStep m h (localJ m h u).val u.val := by
  obtain ⟨_,_,_,t,_⟩ := a.subsolution u
  have he := t.to_bounded
  rw [localJ,dite_eq_left he]
  exact he.choose_spec

theorem Approach.pointwise (a : Approach m h M S H R) (u : bounded (volume : Measure E)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ᵐ x, Tendsto (fun n => states R H u (j n) x) atTop (𝓝 ((localJ m h u).val x)) := by
  obtain ⟨j,hj,w,t,hc⟩ := a.subsolution u
  have hh := ge_of_tendsto a.lengths (Eventually.of_forall fun n => (a.term n).length.le)
  refine ⟨j,hj,?_⟩
  filter_upwards [hc,t.unique (a.stationary u) a.power hh] with x hx he
  rwa [← he]

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
