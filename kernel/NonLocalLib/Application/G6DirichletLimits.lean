module

public import NonLocalLib.Application.G6GraphIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, variational convergence and compactness of the two Dirichlet energies

García Trillos and Slepčev, A variational approach to the consistency of
spectral clustering, author manuscript (2015), pp. 9–11, Theorems 1.4 and 1.6.
The same sample event gives both variational limits, with the bandwidth
rates (1.16) and the constants (1.9), (1.21).
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

/-- The two energies use the same realized point cloud. Only
nonnegative radii are subject to (K1)–(K3). -/
theorem joint_limit (h : Region D μ ρ a b) (hw : Draws P μ Z) :
    ∀ᵐ ω ∂P, ∀ ε, Bandwidth (finrank ℝ E) ε → ∀ η, RadialData η (finrank ℝ E) →
      ∀ e : E, ‖e‖ = 1 →
      let z := fun i => Z i ω
      let ν := pointsLaw z
      let β := mass η (volume : Measure E)
      let σ := sigma η e
      (TLlimit μ ν (graph14 η z ε) (limitEnergy D ρ σ) ∧ TLcompact μ ν (graph14 η z ε)) ∧
      (TLlimit μ ν (graph16 η z ε) (fun u => limitEnergy D ρ (σ/β)
        (fun x => u x / Real.sqrt (ρ x))) ∧ TLcompact μ ν (graph16 η z ε)) := by
  let := h.nontrivial
  filter_upwards [transfer h hw,matched h hw] with ω ht hs
  intro ε hε η hη e he z ν β σ
  obtain ⟨hp,hm⟩ := hη.extend
  obtain ⟨_,hh⟩ := hs
  obtain ⟨S,_,_⟩ := hh ε hε
  obtain ⟨h1,h2⟩ := formulas hη hε S
  obtain ⟨hb,hcc,hc,hd⟩ := ht ε hε _ hp hm _ (h.continuum hp hm he) (h.compact hp)
  obtain ⟨hσ,hβ⟩ := extend_constants η e
  obtain ⟨hβ',_⟩ := coefficients_pos hp hm he
  rw [h1,hσ] at hb
  rw [h2,normalized_energy h.domain ρ hβ',hσ,hβ] at hc
  rw [h2] at hd
  rw [h1] at hcc
  exact ⟨⟨hb,hcc⟩,hc,hd⟩

#print axioms joint_limit

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

-- claim: G6-t1-4@1
/-- Theorem 1.4, author manuscript p. 9. The sequential lower bound
and recovery use the transport distance (2.7), with the ordered sum
(1.18) and the weighted weak-gradient functional (1.19). -/
theorem theorem14 (h : Region D μ ρ a b) (hw : Draws P μ Z) :
    ∀ᵐ ω ∂P, ∀ ε, Bandwidth (finrank ℝ E) ε → ∀ η, RadialData η (finrank ℝ E) →
      ∀ e : E, ‖e‖ = 1 →
      let z := fun i => Z i ω
      TLlimit μ (pointsLaw z) (graph14 η z ε) (limitEnergy D ρ (sigma η e)) ∧
        TLcompact μ (pointsLaw z) (graph14 η z ε) :=
  (joint_limit h hw).mono fun _ hs ε hε η hη e he => (hs ε hε η hη e he).1

-- claim: G6-t1-6@1
/-- Theorem 1.6, author manuscript pp. 10–11. Both TL² Γ-convergence
and compactness for the normalized sum (1.22). The gradient in
(1.23) acts on u/√ρ, with no derivative assumption on ρ. -/
theorem theorem16 (h : Region D μ ρ a b) (hw : Draws P μ Z) :
    ∀ᵐ ω ∂P, ∀ ε, Bandwidth (finrank ℝ E) ε → ∀ η, RadialData η (finrank ℝ E) →
      ∀ e : E, ‖e‖ = 1 →
      let z := fun i => Z i ω
      let β := mass η (volume : Measure E)
      TLlimit μ (pointsLaw z) (graph16 η z ε)
        (fun u => limitEnergy D ρ (sigma η e/β) (fun x => u x / Real.sqrt (ρ x))) ∧
      TLcompact μ (pointsLaw z) (graph16 η z ε) :=
  (joint_limit h hw).mono fun _ hs ε hε η hη e he => (hs ε hε η hη e he).2

#print axioms theorem14
#print axioms theorem16

end NonLocalLib.Application.G6.Physical
