module

public import NonLocalLib.Application.G5CloudBound
public import NonLocalLib.Application.G5Transport
public import NonLocalLib.Application.G6CloudSampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, precompactness in TL¹

Equation (4) counts ordered pairs. At sample size k+1, each label carries mass 1/(k+1). The matching event works for every admissible scale sequence.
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
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {z : ℕ → E}
attribute [local instance] pointsLaw_prob

/-- Radial assumptions K1–K3 on page 3. The moment is of order
one, i.e. the power of the radius in polar coordinates is d. -/
structure Assumptions (η : ℝ → ℝ) (d : ℕ) : Prop where
  nonnegative : ∀ r ≥ 0, 0 ≤ η r
  positive : 0 < η 0
  continuous : ContinuousWithinAt η (Ici 0) 0
  decreasing : AntitoneOn η (Ici 0)
  finite : IntegrableOn (fun r : ℝ => r^d * η r) (Ioi 0)

theorem Assumptions.profile {d : ℕ} (h : Assumptions η d) : Profile (extendProfile η) :=
  from_radii h.nonnegative h.decreasing h.positive h.continuous

/-- Full ordered sum (4). The sample of size k+1 has weight 1/(k+1)
at each label, including labels that might coincide. -/
def graphTV (η : ℝ → ℝ) (z : ℕ → E) (ε : ℕ → ℝ) (k : ℕ) (u : E → ℝ) :=
  let x := fun i : Fin (k+1) => z i.val
  let W := NonLocalLib.Kernel.RadialGraph.weight η (finrank ℝ E) (ε (k+1)) x
  (∑ i, ∑ j, W i j * |u (x i)-u (x j)|) / ((k+1:ℝ)^2 * ε (k+1))

omit [IsProbabilityMeasure μ] in
theorem graph_formula (hη : Assumptions η (finrank ℝ E)) (hε : Bandwidth (finrank ℝ E) ε)
    (S : Sampling μ (pointsLaw z) (stepSize ε)) :
    (fun n => energy (extendProfile η) (pointsLaw z n) (finrank ℝ E) 1 (stepSize ε n)) =
      graphTV η z ε := by
  funext k u
  have hr := hε.positive _ (Nat.succ_pos k)
  have h1 := (S.finite_mem k u).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have he := SamplingLimit.ordered hη.profile (finrank ℝ E) hr (pointsLaw_labels z k) h1
  simpa [graphTV,stepSize,Real.norm_eq_abs,NonLocalLib.Kernel.RadialGraph.weight,
    extendProfile,max_eq_left (div_nonneg dist_nonneg hr.le)] using he

-- claim: G5-t1-2@1
/-- Theorem 1.2, author manuscript (2014), p. 4, equations (4), (5)
and (8). One probability-one event works for every admissible
bandwidth and radial profile. Each subsequence of functions with
bounded empirical L¹ norms and graph variation contains a further
subsequence converging in the coupling metric of page 3. -/
theorem theorem12 (h : Region D μ ρ a b) (hw : Draws P μ Z) :
    ∀ᵐ ω ∂P, ∀ ε, Bandwidth (finrank ℝ E) ε → ∀ η, Assumptions η (finrank ℝ E) →
      let z := fun i => Z i ω
      TLcompactOne μ (pointsLaw z) (graphTV η z ε) := by
  filter_upwards [matched h hw] with ω hω
  intro ε hε η hη z
  obtain ⟨_,hs⟩ := hω
  obtain ⟨S,_,_⟩ := hs ε hε
  have hc := SamplingLimit.variation_compact hη.profile S (compact (toDomain h) hη.profile)
  rw [graph_formula hη hε S] at hc
  exact to_compact hc

#print axioms Assumptions.profile
#print axioms graph_formula
#print axioms theorem12

end NonLocalLib.Application.G5.Variation
