module

public import NonLocalLib.Application.E6LocalOrderLaplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuity of the solution map up to the classical porous medium equation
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

open Laplacian

-- claim: E6-t10-2@1
/-- Theorem 10.2, pp. 38–39. Extend the signed L¹ evolution of Theorem
10.1 jointly in m, σ and the initial datum, with the compact-open
topology on paths. At σ = 2 each implicit step is the unique bounded
integrable solution of the classical porous medium resolvent on bounded
data. Its contraction extension generates the indicated mild evolution. -/
theorem local_continuity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :
    Continuous (extendedMap E) ∧
    (∀ (z : domain E) (f : State E), extendedMap E (includeDomain z,f) = solution E (z,f)) ∧
    ∀ (m : ℝ) (hm : 0 < m) (hd : (finrank ℝ E : ℝ)*(1-m) ≤ 2),
      (∀ r > 0, LipschitzWith 1 (fun u : bounded (volume : Measure E) => (localJ m r u).val) ∧
        ∀ u : bounded (volume : Measure E), PorousStep m r (localJ m r u).val u.val ∧
          ∀ w, PorousStep m r w u.val → w =ᵐ[volume] ((localJ m r u).val : E → ℝ)) ∧
      ∀ f : State E, Mild (localJ m) f (extendedMap E (face hm hd,f)) ∧
        ∀ U, Mild (localJ m) f U → U = ⇑(extendedMap E (face hm hd,f)) := by
  refine ⟨extended_continuous E,fun z f => ContinuousMap.ext (inside_value z f),?_⟩
  intro m hm hd
  have a := approach_two hm (interior_limit hm hd)
  constructor
  · intro r hr
    refine ⟨a.lip hr,?_⟩
    intro u
    have hs := (a.fixed hr).stationary u
    exact ⟨porous_iff.mp hs,fun _ hw => (porous_iff.mpr hw).unique hs hm hr.le⟩
  · intro f
    have hu := boundary_mild hm hd f
    exact ⟨hu,fun _ hv => hv.unique hu⟩

#print axioms local_continuity

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
