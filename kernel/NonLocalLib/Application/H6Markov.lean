module

public import NonLocalLib.Application.H6Cauchy

@[expose] public section
noncomputable section

/-!
# H6 · independent Markov time change

In the Banach space, the transition family of the independent
time change is the average of the original transition operators
against the inverse clock law. This convention also applies to Lᵖ,
where a point evaluation need not be defined. For scalar observations
the product-law identity is given separately.
-/

namespace NonLocalLib.Application.H6Markov
open MeasureTheory Set Filter Topology NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application.H6Subordinator NonLocalLib.Application.H6Generator NonLocalLib.Application.H6Expectation
open NonLocalLib.Application.H6Dynamics NonLocalLib.Application.H6Cauchy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {φ : ℝ → ℝ} {κ : ℝ} {μ : Measure ℝ} [SFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E}

def transition (P : Measure Ω) (U : Ω → ℝ → ℝ) (T : ℝ → E →L[ℝ] E)
    (x : E) (t : ℝ) :=
  ∫ r, orbit (H6Cauchy.extend T) x r ∂P.map (fun ω => inverse (U ω) t)

omit [CompleteSpace E] [SFinite μ] in
theorem condition (h : Process P U φ κ μ) (hT : SemigroupOn T) (x : E) :
    transition P U T x = mix P U (orbit T x) := by
  obtain ⟨S,hS,he⟩ := h.regularize
  rw [← same_orbit hS he x]
  ext t
  have hm : Measurable (fun ω => inverse (S ω) t) :=
    hS.read_meas.comp (measurable_id.prodMk measurable_const)
  have he' : (fun ω => inverse (S ω) t) =ᵐ[P] (fun ω => inverse (U ω) t) := by
    filter_upwards [he] with ω hω
    rw [hω]
  rw [transition,← Measure.map_congr he',integral_map hm.aemeasurable
    ((action hT).strong x).aestronglyMeasurable]
  rfl

omit [SFinite μ] in
theorem observable (h : Process P U φ κ μ) (hT : SemigroupOn T) (x : E)
    (ℓ : E →L[ℝ] ℝ) (t : ℝ) :
    ℓ (transition P U T x t) = ∫ ω, ℓ (T (inverse (U ω) t) x) ∂P := by
  obtain ⟨S,hS,he⟩ := h.regularize
  rw [condition h hT,← same_orbit hS he x,mix,
    ← ℓ.integral_comp_comm (slice_int hS ((action hT).curve x) t)]
  apply integral_congr_ae
  filter_upwards [he] with ω hω
  rw [← hω,orbit,H6Cauchy.extend,max_eq_right ((hS.paths ω).inverse_nonneg _)]

variable {W A : Type*} [MeasurableSpace W]

/-- A scalar transition at a state can use the continuous evaluation
functional when available. More generally any continuous linear
observation with a scalar transition realization is allowed. -/
def Independent (P : Measure Ω) (U : Ω → ℝ → ℝ) (T : ℝ → E →L[ℝ] E)
    (x : E) (Q : Measure W) (X : W → ℝ → A) (f : A → ℝ) (ℓ : E →L[ℝ] ℝ) :=
  (∀ r ≥ 0, ℓ (T r x) = ∫ ξ, f (X ξ r) ∂Q) →
    ∀ t ≥ 0, Integrable (fun p : Ω × W => f (X p.2 (inverse (U p.1) t))) (P.prod Q) →
      ℓ (transition P U T x t) =
        ∫ p : Ω × W, f (X p.2 (inverse (U p.1) t)) ∂P.prod Q

omit [SFinite μ] in
theorem independence (h : Process P U φ κ μ) (hT : SemigroupOn T)
    (Q : Measure W) [IsProbabilityMeasure Q] (X : W → ℝ → A) (f : A → ℝ)
    (ℓ : E →L[ℝ] ℝ) (x : E) : Independent P U T x Q X f ℓ := by
  intro hx t _ hi
  obtain ⟨S,hS,he⟩ := h.regularize
  rw [observable h hT,integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [he] with ω hω
  rw [← hω]
  exact hx _ ((hS.paths ω).inverse_nonneg _)

-- claim: H6-t1-1@1
/-- Theorem 1.1, p. 3. For a transition semigroup, average over the
independent inverse clock. The state-space solution is unique in B.
The last two conclusions give its Bochner interpretation under every
continuous linear observation and the corresponding product law when
the scalar observable is integrable. -/
theorem markov (h : Process P U φ κ μ) (hT : SemigroupOn T) (hg : graph T x y)
    (Q : Measure W) [IsProbabilityMeasure Q] (X : W → ℝ → A) (f : A → ℝ) :
    Solves T κ μ x (transition P U T x) (transition P U T y) ∧
    (∀ u v, Solves T κ μ x u v → u = transition P U T x) ∧
    (∀ (ℓ : E →L[ℝ] ℝ) (t : ℝ),
      ℓ (transition P U T x t) = ∫ ω, ℓ (T (inverse (U ω) t) x) ∂P) ∧
    (∀ ℓ : E →L[ℝ] ℝ, Independent P U T x Q X f ℓ) := by
  obtain ⟨hs,hu⟩ := cauchy h hT hg
  refine ⟨?_,?_,observable h hT x,fun ℓ => independence h hT Q X f ℓ x⟩
  · rwa [condition h hT,condition h hT]
  rw [condition h hT]
  exact hu

#print axioms markov

end NonLocalLib.Application.H6Markov
