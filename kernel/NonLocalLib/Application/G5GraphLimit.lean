module

public import NonLocalLib.Application.G5Compact
public import NonLocalLib.Application.G5Continuum
public import NonLocalLib.Application.G5CouplingLimit
public import NonLocalLib.Application.G6EnergyTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, the two inequalities on empirical measures

The continuum result and the almost sure matching event feed the discrete transfer on the varying L¹ spaces.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {y : ℕ → E} {e : E}
attribute [local instance] pointsLaw_prob

theorem Assumptions.moment {d : ℕ} (hη : Assumptions η d) :
    firstMoment (extendProfile η) d := by
  apply hη.finite.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [extendProfile,max_eq_left (le_of_lt hr)]

theorem tension_original (η : ℝ → ℝ) (e : E) :
    tension (extendProfile η) e = tension η e := by
  simp only [tension,extendProfile,max_eq_left (norm_nonneg _)]

omit [IsProbabilityMeasure μ] in
theorem limit_respects (h : Region D μ ρ a b) (hu : MemLp u 1 μ)
    (hv : MemLp v 1 μ) (he : u =ᵐ[μ] v) (c : ℝ) :
    limitTV D μ ρ c u = limitTV D μ ρ c v := by
  have hh : rep D μ u =ᵐ[vol] rep D μ v := by
    filter_upwards [h.inside_ae ((same (toDomain h) hu).trans (he.trans (same (toDomain h) hv).symm))] with x hx
    by_cases hd : x ∈ D
    · exact hx hd
    exact (rep_off _ _ hd).trans (rep_off _ _ hd).symm
  have hf (F : E → E) : pairing F (rep D μ u) = pairing F (rep D μ v) :=
    integral_congr_ae (hh.mono fun _ hx => congrArg (_ * ·) hx)
  simp only [limitTV,variation,hf]

omit [IsProbabilityMeasure μ] in
theorem graph_respects (hη : Assumptions η (finrank ℝ E)) (hε : Bandwidth (finrank ℝ E) ε)
    (S : Sampling μ (pointsLaw y) (stepSize ε)) (k : ℕ)
    (he : u =ᵐ[pointsLaw y k] v) : graphTV η y ε k u = graphTV η y ε k v := by
  rw [← graph_formula hη hε S]
  exact energy_respects _ _ _ _ _ _ he

theorem graph_limit (h : Region D μ ρ a b) (hη : Assumptions η (finrank ℝ E))
    (hε : Bandwidth (finrank ℝ E) ε) (he : ‖e‖ = 1)
    (S : Sampling μ (pointsLaw y) (stepSize ε)) (hs : ∀ k, MapsTo (S.move k) D D) :
    TLlimitOne μ (pointsLaw y) (graphTV η y ε) (limitTV D μ ρ (tension η e)) := by
  have H := SamplingLimit.variation hη.profile S (continuum (toDomain h) hη.profile hη.moment he)
  rw [graph_formula hη hε S,tension_original] at H
  exact to_limit_one h.bounded.isCompact_closure
    (h.concentrated.mono fun _ hx => subset_closure hx) (cloud_in h S hs) H

/-- G5 Theorem 1.1, author manuscript (2014), pp. 3–4, (4)–(8) and
Definitions 2.6 and 2.11. On a probability-one event the lower bound
holds along every subsequence converging in TL¹, and every L¹ function
has a recovery sequence. The limit is the surface tension times (7).
Any unit direction can be used in (6). -/
theorem theorem11 (h : Region D μ ρ a b) (hw : Draws P μ Z) :
    ∀ᵐ outcome ∂P, ∀ ε, Bandwidth (finrank ℝ E) ε → ∀ η, Assumptions η (finrank ℝ E) →
      ∀ e : E, ‖e‖ = 1 →
      let y := fun i => Z i outcome
      TLlimitOne μ (pointsLaw y) (graphTV η y ε) (limitTV D μ ρ (tension η e)) := by
  filter_upwards [matched h hw] with outcome hevent
  intro ε hε η hη e he y
  obtain ⟨_,hs⟩ := hevent
  obtain ⟨S,_,hin⟩ := hs ε hε
  exact graph_limit h hη hε he S hin

#print axioms Assumptions.moment
#print axioms tension_original
#print axioms limit_respects
#print axioms graph_respects
#print axioms graph_limit
#print axioms theorem11

end NonLocalLib.Application.G5.Variation
