module

public import NonLocalLib.Application.H6Dynamics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

/-!
# H6 · the fractional Cauchy problem

We prove the combined derivative in (2.8), including κ on the ordinary
increment. All Laplace identities are derived in the ambient Banach
space. No boundedness of the infinitesimal generator is assumed.
-/

namespace NonLocalLib.Application.H6Cauchy
open MeasureTheory Set Filter Topology NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application.H6Subordinator NonLocalLib.Application.H6Laplace NonLocalLib.Application.H6Generator
open NonLocalLib.Application.H6Memory NonLocalLib.Application.H6Tail NonLocalLib.Application.H6Expectation
open NonLocalLib.Application.H6Dynamics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U S : Ω → ℝ → ℝ} {φ : ℝ → ℝ} {κ : ℝ} {μ : Measure ℝ} [SFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {u v : ℝ → E}

/-- Only nonnegative times are prescribed. -/
structure SemigroupOn (T : ℝ → E →L[ℝ] E) : Prop where
  start : ∀ x, T 0 x = x
  add : ∀ r ≥ 0, ∀ t ≥ 0, ∀ x, T (r+t) x = T r (T t x)
  strong : ∀ x, ContinuousOn (orbit T x) (Ici 0)
  bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, ‖T t‖ ≤ M

def extend (T : ℝ → E →L[ℝ] E) (r : ℝ) := T (max 0 r)

omit [CompleteSpace E] in
theorem action (hT : SemigroupOn T) : Action (extend T) := by
  obtain ⟨M,hM,h⟩ := hT.bounded
  refine ⟨fun x => by simpa [extend] using hT.start x,?_,?_,M,hM,
    fun r => h _ (le_max_left _ _)⟩
  · intro r hr t ht z
    simp only [extend,max_eq_right hr,max_eq_right ht,max_eq_right (add_nonneg hr ht)]
    exact hT.add _ hr _ ht _
  intro z
  exact (hT.strong z).comp_continuous (continuous_const.max continuous_id)
    (fun r => le_max_left _ _)

omit [CompleteSpace E] in
theorem domain : graph (extend T) x y ↔ graph T x y := by
  have eq : orbit (extend T) x =ᶠ[𝓝[≥] 0] orbit T x := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [orbit,orbit,extend,max_eq_right (show 0 ≤ t from ht)]
  exact ⟨fun h => HasDerivWithinAt.congr_of_eventuallyEq_of_mem h eq.symm le_rfl,
    fun h => HasDerivWithinAt.congr_of_eventuallyEq_of_mem h eq le_rfl⟩

omit [CompleteSpace E] [SFinite μ] in
theorem extension : Solves (extend T) κ μ x u v ↔ Solves T κ μ x u v := by
  constructor
  · intro q
    exact ⟨q.state,q.field,q.start,fun _ ht => domain.mp (q.generator _ ht),q.memory,q.rate⟩
  intro q
  exact ⟨q.state,q.field,q.start,fun _ ht => domain.mpr (q.generator _ ht),q.memory,q.rate⟩

omit [CompleteSpace E] [IsProbabilityMeasure P] in
theorem same_orbit (hS : H6Slope.Clock P S φ) (he : S =ᵐ[P] U) (x : E) :
    mix P S (orbit (extend T) x) = mix P U (orbit T x) := by
  rw [← same he]
  ext t
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change extend T (inverse (S ω) t) x = T (inverse (S ω) t) x
  rw [extend,max_eq_right ((hS.paths ω).inverse_nonneg _)]

theorem existence (h : Process P U φ κ μ) (hS : H6Slope.Clock P S φ)
    (hT : Action T) (hg : graph T x y) :
    Solves T κ μ x (mix P S (orbit T x)) (mix P S (orbit T y)) := by
  have hu := H6Expectation.curve hS (hT.curve x)
  have hv := H6Expectation.curve hS (hT.curve y)
  have hx (t : ℝ) (ht : t ≤ 0) : mix P S (orbit T x) t = x := by
    rw [start hS _ ht,orbit,hT.start]
  refine ⟨hu,hv,hx,fun t _ => lift hS hT hg t,
    fun t _ => absolute (good h) (hu.sub (curve_const x)) t,
    (criterion h hu hv hx).mpr ?_⟩
  intro a ha
  rw [image_integral hS (hT.curve y) ha, image_integral hS (hT.curve x) ha,
    hT.identity.mp hg _ (hS.pos ha),smul_sub,smul_comm]

theorem uniqueness (h : Process P U φ κ μ) (hS : H6Slope.Clock P S φ)
    (hT : Action T) (q : Solves T κ μ x u v) :
    u = mix P S (orbit T x) := by
  have hv := H6Expectation.curve hS (hT.curve x)
  ext t
  rcases le_or_gt t 0 with ht|ht
  · rw [q.start t ht,start hS _ ht,orbit,hT.start]
  exact unique q.state.good hv.good q.state.cont hv.cont
    (fun a ha => (transformed h hT q ha).trans (image_integral hS (hT.curve x) ha).symm) ht

-- claim: H6-t2-3@2
/-- Corrected Theorem 2.3, pp. 6–7. The generator domain is defined
by the right derivative of a strongly continuous semigroup. Solution
curves on nonnegative times are extended constantly to negative times.
In (ii) the derivative is of κ(u−f)+Iʷ(u), as required by (2.8). -/
theorem cauchy (h : Process P U φ κ μ) (hT : SemigroupOn T) (hg : graph T x y) :
    Solves T κ μ x (mix P U (orbit T x)) (mix P U (orbit T y)) ∧
    ∀ u v, Solves T κ μ x u v → u = mix P U (orbit T x) := by
  obtain ⟨S,hS,he⟩ := h.regularize
  rw [← same_orbit hS he x, ← same_orbit hS he y]
  exact ⟨extension.mp (existence h hS (action hT) (domain.mpr hg)),
    fun _ _ q => uniqueness h hS (action hT) (extension.mpr q)⟩

#print axioms cauchy

end NonLocalLib.Application.H6Cauchy
