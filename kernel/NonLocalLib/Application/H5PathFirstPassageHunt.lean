module

public import NonLocalLib.Application.H5PathCrossingStrong

/-!
# H5 · Hunt process for the leading position (Theorem 3.1)

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1704, 1708–1709
and 1715–1717. DOI 10.1214/13-AOP905.
Only the operational Feller assumptions are needed. The deterministic-time
Markov tests use continuous functions vanishing at infinity; no strong Markov
or quasi-left-continuity assumption on either process is used. The additional
generator formula in Section 2 is not needed. The filtration is the supplied
one, completed for each starting law. See also (2.3), (2.4), (2.8) and (3.1).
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

-- claim: H5-t3-1@1
/-- The actual first-passage pair is a Hunt process. The observation field is
the original filtration stopped at the infimum in (2.4). The last two clauses
also allow an optional time equal to infinity outside the event of interest. -/
theorem firstPassageHunt
    (hP : ∀ z, IsProbabilityMeasure (L z))
    (hB : ∀ g : Path X → ℝ, Measurable g → (∀ p, |g p| ≤ 1) →
      Measurable (fun z => ∫ p, g p ∂L z))
    (h₀ : ∀ z, ∀ᵐ p ∂L z, p 0 = z)
    (hc : ∀ z, ∀ᵐ p ∂L z, Clock p)
    (ha : ∀ z, Adapted (J z)) (hu : ∀ z, FullConditions (J z) (L z))
    (hm : ∀ z, FullTests (J z) A (L z)) :
    let h : FullData A L J := ⟨laws_measurable hP hB,hP,h₀,
      fun z => (hc z).mono fun _ hp => hp.regular,ha,hu,hm⟩
    (∀ z t, Stopping (J z) (firstAbove t)) ∧
    (∀ z t B, MeasurableSet[observed h z t] B ↔ Sees (J z) (firstAbove t) B) ∧
    (∀ z, CompleteHistory (L z) (observed h z)) ∧
    (∀ z t, Measurable[observed h z t] (crossing t)) ∧
    (∀ z, ∀ᵐ p ∂L z,
      (∀ t, ((crossing t p).2 : ℝ) = (p (firstAbove t p)).2 - t) ∧
      (∀ t, Tendsto (fun u => crossing u p) (𝓝[>] t) (𝓝 (crossing t p))) ∧
      ∀ t, ∃ y, Tendsto (fun u => crossing u p) (𝓝[<] t) (𝓝 y)) ∧
    (∀ s t y, renewalQ L s t (fun _ => 1) y = 1) ∧
    (∀ (g : X × ℝ≥0 → ℝ) (C : ℝ), Measurable g → (∀ y, |g y| ≤ C) →
      Measurable (fun y : (ℝ × ℝ) × (X × ℝ≥0) => renewalQ L y.1.1 y.1.2 g y.2) ∧
      (∀ s t y, |renewalQ L s t g y| ≤ C) ∧
      (∀ s y, renewalQ L s s g y = g y) ∧
      (∀ a s t, a ≤ s → s ≤ t → ∀ y,
        renewalQ L a s (renewalQ L s t g) y = renewalQ L a t g y) ∧
      ∀ z T (ht : Time (observed h z) T) d, 0 ≤ d →
        (L z).completion[(fun p => g (crossing (T p+d) p)) ∘ rawMap (L z) | fieldAt h z T ht]
          =ᵐ[(L z).completion] (fun p => renewalQ L (T p) (T p+d) g
            (crossing (T p) p)) ∘ rawMap (L z)) ∧
    (∀ z (S : ℕ → Path X → ℝ) (T : Path X → ℝ),
      (∀ n, Time (observed h z) (S n)) → Time (observed h z) T →
      (∀ᵐ p ∂L z, Monotone (fun n => S n p) ∧ Tendsto (fun n => S n p) atTop (𝓝 (T p))) →
      ∀ᵐ p ∂L z, Tendsto (fun n => crossing (S n p) p) atTop (𝓝 (crossing (T p) p))) ∧
    ∀ z U (ht : CutTime (observed h z) U),
      (∀ (g : X × ℝ≥0 → ℝ) (C d : ℝ), 0 ≤ d → Measurable g → (∀ y, |g y| ≤ C) →
        ∀ᵐ p ∂(L z).completion, U (rawMap (L z) p) ≠ ⊤ →
          (L z).completion[(fun p => g (crossing (readTime U p+d) p)) ∘ rawMap (L z) |
            extendedInfo (L z) (observed h z) U ht] p =
          renewalQ L (readTime U (rawMap (L z) p)) (readTime U (rawMap (L z) p)+d) g
            (crossing (readTime U (rawMap (L z) p)) (rawMap (L z) p))) ∧
      ∀ (S : ℕ → Extended X), (∀ n, CutTime (observed h z) (S n)) →
        (∀ᵐ p ∂L z, Monotone (fun n => S n p) ∧ IsLUB (range (fun n => S n p)) (U p)) →
        ∀ᵐ p ∂L z, U p ≠ ⊤ →
          Tendsto (fun n => crossing (readTime (S n) p) p) atTop
            (𝓝 (crossing (readTime U p) p)) := by
  intro h
  obtain ⟨_,hH,_,_,_,_,_,_,_,h1,hop⟩ := hunt31 h
  refine ⟨h.first_stops,h.first_field,hH,h.adapted_crossing,?_,?_,?_,?_,?_⟩
  · exact fun z => (h.regular z).mono fun p hp => ⟨hp.residual_at,hp.crossing_paths⟩
  · rw [h.renewal_eq]
    exact h1
  · intro g C hg hb
    obtain ⟨hM,hB',_,hD,hCK,_⟩ := hop g C hg hb
    refine ⟨?_,?_,?_,?_,fun _ _ ht _ hd => h.crossing_strong ht hd hg hb⟩
    · rwa [h.renewal_eq]
    · rwa [h.renewal_eq]
    · rwa [h.renewal_eq]
    · rwa [h.renewal_eq]
  · exact fun _ _ _ hs ht hw => h.crossing_quasi hs ht hw
  exact fun _ _ ht => ⟨fun _ _ _ hd hg hb => h.crossing_extended ht hd hg hb,
    h.crossing_limit ht⟩

#print axioms firstPassageHunt

end NonLocalLib.Application.H5Path
