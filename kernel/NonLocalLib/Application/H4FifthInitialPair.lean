module

public import NonLocalLib.Application.H4FifthContinuousSource
public import NonLocalLib.Application.H4FifthHeatModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Initial L² data and the Dirichlet graph in arbitrary dimension
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real Modes
namespace Unique
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
    {ν : Measure D} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} {φ : ℕ → C(D,ℝ)}
    {u v d e : ℝ × D → ℝ} {β t : ℝ} {μ : ℕ → ℝ} {f : ℕ → D → ℝ}
variable {g : C(D,ℝ)}
variable {T : ℝ → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν} {y : C(D,ℝ)}

variable [SecondCountableTopology D] {w : Lp ℝ 2 ν}

/-- The input before choosing a representative of Lg. -/
structure InitialPair (T : ℝ → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) (B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν))
    (φ : ℕ → C(D,ℝ)) (μ : ℕ → ℝ) (g : C(D,ℝ)) (w : Lp ℝ 2 ν) : Prop where
  heat : Dirichlet T B μ
  modes : Represents B φ
  gap : ∃ c > 0, ∀ n, c ≤ μ n
  initial : graph T (embed ν g) w
  absolute : ∃ A : D → ℝ, TendstoUniformly
    (fun k z => ∑ n ∈ Finset.range k, |⟪B n,w⟫ * φ n z|) A atTop

namespace InitialPair

variable (init : InitialPair T B φ μ g w)
include init

-- claim: H4-t3-6@1
/-- The source is supplied only in L². Its continuous representative
and its boundary values follow from the given absolute series. -/
theorem choose_source : ∃ y : C(D,ℝ), HeatData T B φ μ g y ∧ embed ν y = w ∧
    ∀ z, (∀ n, φ n z = 0) → y z = 0 := by
  obtain ⟨y,hy,hz⟩ := init.modes.extension w init.absolute
  refine ⟨y,⟨init.heat,init.modes,init.gap,?_,?_⟩,hy,hz⟩
  · rw [hy]
    exact init.initial
  have hh (n : ℕ) : coefficient B n y = ⟪B n,w⟫ := by
    change ⟪B n,embed ν y⟫ = _
    rw [hy]
  simp_rw [hh]
  exact init.absolute

-- claim: H4-t4-4@1
/-- A single initial graph pair suffices for the iterated generator
on the spatial Hilbert space. The operator and its square have
continuous representatives constructed in the proof. -/
theorem iterated [ν.IsOpenPosMeasure] (H : Stable P U (1/2)) :
    ∃ y : C(D,ℝ), ∃ u v e : ℝ → C(D,ℝ),
      embed ν y = w ∧ u 0 = g ∧ v 0 = y ∧
      (∀ z, (∀ n, φ n z = 0) → ∀ r, u r z = 0 ∧ v r z = 0) ∧
      ∀ r > 0, graph T (embed ν (u r)) (embed ν (v r)) ∧
        graph T (embed ν (v r)) (embed ν (e r)) ∧
        HasDerivAt u ((1/√(π*r)) • y + e r) r := by
  obtain ⟨y,h,hy,_⟩ := init.choose_source
  refine ⟨y,(h.input.wave H).state,h.input.first H,h.input.second H,
    hy,h.input.initial H,h.input.applied_initial H,(h.square H zero_lt_one).2.2.2.2.2,?_⟩
  intro r hr
  obtain ⟨_,_,h₁,h₂,h₃,_⟩ := h.square H hr
  exact ⟨h₁,h₂,h₃⟩

#print axioms choose_source
#print axioms iterated

end InitialPair
end Unique

end NonLocalLib.Application.H4.Fifth
