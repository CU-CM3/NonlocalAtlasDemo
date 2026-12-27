module

public import NonLocalLib.Application.E6BayData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Theorem 4.1 for signed data on a bounded domain

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011),
pp. 11–13, 17. SHA256
0e97ec416a842660760f7e0d31aa751537ec9835ac9c6c57074ed279eea639b1.

The operator is specified via the energy space with zero lateral
boundary data, the trace and the weighted cylinder identity. The
equivalence with the spectral definition stated on p. 13 is not
reproved here. No solution, smoothing bound, or energy estimate is
assumed as input to this result.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Continue.Spectral Module E6Continue.Entropy
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
open E6Mild (Resolver width)
open E6EulerGrid E6EulerContinuity
open E6Continue.Clock (mu mu_pos)
open E6TimePairing (lin)
local notation "State₀" => Lp ℝ 1 (volume.restrict Ω)
variable {R : Flow (bounded (volume.restrict Ω))}
    {U : ℝ → Lp ℝ 1 (volume.restrict Ω)}
    {J : Resolver (volume.restrict Ω)}
    {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
    {V : ℝ → chamber volume Ω hσ} {a b t ε : ℝ}

variable {P F G W : chamber volume Ω hσ} {u v y g f : Lp ℝ 1 (volume.restrict Ω)}
local notation "H₀" => chamber volume Ω hσ

variable {x : Lp ℝ 1 (volume.restrict Ω)}

variable {W₀ : Curve (chamber volume Ω hσ)} {hm : 0 < m}
  {q : ℝ≥0 → bounded (volume.restrict Ω)}

-- claim: E6-t4-1@1
/-- The bounded-domain Dirichlet problem in the equivalent cylinder
formulation of Definition 4.2. Above the critical power every weak
solution is strong. In the other range the required L¹ initial state
is constructed from the given Lᵖ datum, also when p is infinity. -/
theorem dirichlet_wellposed (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) :
    (max ((finrank ℝ E:ℝ)-σ) 0 / (finrank ℝ E:ℝ) < m →
      ∀ f : State₀, (∃! u, CylinderWeak hb hσ m f u) ∧
        ∀ u, CylinderWeak hb hσ m f u → CylinderStrong hb hσ m f u) ∧
    (m ≤ max ((finrank ℝ E:ℝ)-σ) 0 / (finrank ℝ E:ℝ) →
      ∀ p : ℝ≥0∞, ENNReal.ofReal ((1-m)*(finrank ℝ E:ℝ)/σ) < p →
      ∀ g : E → ℝ, MemLp g p (volume.restrict Ω) →
        ∃ f : State₀, (⇑f =ᵐ[ν₀] g) ∧ ∃! u, CylinderStrong hb hσ m f u) := by
  obtain ⟨R,hr⟩ := dynamics ho hb hσ hm
  constructor
  · intro hc f
    have hf : Admissible (volume.restrict Ω) m σ f := fun he => (hc.not_ge he).elim
    have h := solution ho hm hr hf
    refine ⟨⟨_,h.1,fun _ hv => hv.unique h.1 ho hm⟩,?_⟩
    intro v hv
    rw [hv.unique h.1 ho hm]
    exact h
  intro hc p hp g hg
  obtain ⟨f,he,hf⟩ := initial_power hb hσ hm hc hp hg
  have h := solution ho hm hr hf
  exact ⟨f,he,_,h,fun _ hv => hv.1.unique h.1 ho hm⟩

#print axioms dirichlet_wellposed

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
