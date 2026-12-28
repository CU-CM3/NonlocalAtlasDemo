module

public import NonLocalLib.Application.H5PathInfiniteTimes
public import NonLocalLib.Application.H5PathHunt

/-!
# H5 · Actual first passage and the observation field

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1704, 1708–1709
and 1715–1717. DOI 10.1214/13-AOP905.
The raw definition uses the infimum over positive times from (2.4).
The countably sampled version agrees on one full-measure event, simultaneously
at every real time. Completeness then identifies the two stopped fields, not
just the corresponding deterministic-time distributions.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {A : Action (Phase X)} {L : Family X} {J : X × ℝ → Flow X}
    {p : Path X} {z : X × ℝ}

def firstAbove (t : ℝ) (p : Path X) : ℝ≥0 :=
  sInf {u : ℝ≥0 | 0 < u ∧ t < (p u).2}

/-- (Y,R) as in (2.3) and (2.8), p. 1704. -/
def crossing (t : ℝ) (p : Path X) : X × ℝ≥0 :=
  ((p (firstAbove t p)).1, ((p (firstAbove t p)).2 - t).toNNReal)

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Clock.regular (hp : Clock p) : Regular p :=
  ⟨hp,p.property.right,p.property.left⟩

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.crossing_eq (hp : Regular p) (t : ℝ) :
    crossing t p = leading t p := by
  simp only [crossing,firstAbove,← hp.first_passage,leading,stateOf,pair,tip,hp.after]
  rfl

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.residual_at (hp : Regular p) (t : ℝ) :
    ((crossing t p).2 : ℝ) = (p (firstAbove t p)).2 - t := by
  exact Real.coe_toNNReal _ (sub_nonneg.mpr (by
    rw [firstAbove,← hp.first_passage]
    exact hp.reaches t))

-- The next renewal is an infimum. It need not be strictly greater than t.
omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.next_renewal (hp : Regular p) (t : ℝ) :
    IsGLB {s | t < s ∧ ∃ u, (p u).2 = s} (p (firstAbove t p)).2 := by
  rw [firstAbove,← hp.first_passage]
  constructor
  · rintro _ ⟨ht,u,rfl⟩
    exact hp.strict.monotone (hp.upper ht)
  intro s hs
  apply ge_of_tendsto (hp.right (epoch t p)).snd_nhds
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact hs ⟨hp.after_lt hu,u,rfl⟩

omit [ProperSpace X] in
theorem FullData.first_field (h : FullData A L J) (z : X × ℝ) (t : ℝ) (B : Set (Path X)) :
    MeasurableSet[observed h z t] B ↔ Sees (J z) (firstAbove t) B := by
  rw [h.observed_iff]
  have he (u : ℝ≥0) : B ∩ {p | epoch t p ≤ u} =ᵐ[L z] B ∩ {p | firstAbove t p ≤ u} := by
    filter_upwards [h.regular z] with p hp
    simp only [mem_inter_iff,mem_ofPred_eq,firstAbove,hp.first_passage]
  exact ⟨fun hb u => (h.usual z).change (hb u) (he u),
    fun hb u => (h.usual z).change (hb u) (he u).symm⟩

omit [ProperSpace X] in
theorem FullData.first_stops (h : FullData A L J) (z : X × ℝ) (t : ℝ) :
    Stopping (J z) (firstAbove t) := by
  have he := (h.first_field z t univ).mp MeasurableSet.univ
  simpa only [Sees,Stopping,univ_inter] using he

-- Startwise measurability of expectations suffices, by testing indicators.
omit [ProperSpace X] [BorelSpace X] in
theorem laws_measurable (hP : ∀ z, IsProbabilityMeasure (L z))
    (hb : ∀ g : Path X → ℝ, Measurable g → (∀ p, |g p| ≤ 1) →
      Measurable (fun z => ∫ p, g p ∂L z)) :
    Measurable L := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have h₁ := hb (B.indicator 1) (measurable_const.indicator hB) (by
    intro p
    by_cases h : p ∈ B <;> simp [h])
  have he : (fun z => L z B) = (fun z => ENNReal.ofReal (∫ p, B.indicator (1 : Path X → ℝ) p ∂L z)) := by
    funext z
    have := hP z
    rw [integral_indicator_one hB,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [he]
  exact h₁.ennreal_ofReal

#print axioms FullData.first_field
#print axioms laws_measurable

end NonLocalLib.Application.H5Path
