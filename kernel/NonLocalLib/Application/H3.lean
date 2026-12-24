module

public import NonLocalLib.Kernel.RandomTime

/-!
# Independent inverse-clock finite-dimensional distributions

H3, Meerschaert and Scheffler, *J. Appl. Probab.* 41 (2004),
Theorem 4.2, equation (4.5), p. 631 (PDF p. 9).
https://www.stt.msu.edu/~mcubed/LimitCTRW.pdf
The journal page was read at the indexed URL. Its current file bytes
were unavailable for comparison to the archived digest.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3

open MeasureTheory NonLocalLib.Kernel.InverseClock NonLocalLib.Kernel.RandomTime

variable {Ω W E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  [MeasurableSpace E] {U : W → ℝ → ℝ} {A : Ω × ℝ → E}

def clockVector (U : W → ℝ → ℝ) (t : ι → ℝ) (w : W) (i : ι) : ℝ :=
  inverse (U w) (t i)

theorem measurable_clockVector (hp : ∀ w, Path (U w))
    (hu : ∀ s ≥ 0, Measurable (fun w => U w s)) (t : ι → ℝ) :
    Measurable (clockVector U t) :=
  Measurable.of_eval fun i => inverse_measurable hp hu (t i)

/-- Compute the whole mixing distribution on lower rectangles in terms
of the forward clock. This uses one path for every observation time. -/
theorem mixing_cdf [Countable ι] (Q : Measure W) (hp : ∀ w, Path (U w))
    (hu : ∀ s ≥ 0, Measurable (fun w => U w s)) (t r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) :
    (Q.map (clockVector U t)) {x | ∀ i, x i ≤ r i} =
      Q {w | ∀ i, t i ≤ U w (r i)} := by
  have hb : MeasurableSet {x : ι → ℝ | ∀ i, x i ≤ r i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
  rw [Measure.map_apply (measurable_clockVector hp hu t) hb]
  congr 1
  ext w
  exact forall_congr' fun i => (hp w).inverse_le_iff (hr i)

/-- Mixture for an arbitrary measurable event of the vector of values.
The spatial process may also have dependent coordinates in time. -/
theorem vector_law (P : Measure Ω) (Q : Measure W)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : ∀ w, Path (U w)) (hu : ∀ s ≥ 0, Measurable (fun w => U w s))
    (ha : Measurable A) (t : ι → ℝ) {B : Set (ι → E)} (hb : MeasurableSet B) :
    (P.prod Q) {p | (fun i => A (p.1,inverse (U p.2) (t i))) ∈ B} =
      ∫⁻ r, P {ω | (fun i => A (ω,r i)) ∈ B} ∂Q.map (clockVector U t) := by
  have hm : Measurable (fun p : Ω × (ι → ℝ) => fun i => A (p.1,p.2 i)) :=
    Measurable.of_eval fun i =>
      ha.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact mix_event P Q hm (measurable_clockVector hp hu t) hb

-- claim: H3-t4-2@1
/-- Independent model of (4.5) for any finite or countable family of observation
times and measurable sets. A jointly measurable process and a strictly
increasing unbounded right-continuous clock starting at zero live on
separate probability spaces. The mixing measure is the joint inverse
clock law, with no moment or coordinate independence assumption. This
does not establish the attraction hypotheses or the Skorokhod path limit.
The indexed journal page was read without rehashing the archived file. -/
theorem finite_dimensional_mixture [Countable ι] (P : Measure Ω) (Q : Measure W)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : ∀ w, Path (U w)) (hu : ∀ s ≥ 0, Measurable (fun w => U w s))
    (ha : Measurable A) (t : ι → ℝ) (B : ι → Set E) (hb : ∀ i, MeasurableSet (B i)) :
    (P.prod Q) {p | ∀ i, A (p.1,inverse (U p.2) (t i)) ∈ B i} =
      ∫⁻ r, P {ω | ∀ i, A (ω,r i) ∈ B i} ∂Q.map (clockVector U t) := by
  have hm : MeasurableSet {x : ι → E | ∀ i, x i ∈ B i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (hb i)
  exact vector_law P Q hp hu ha t hm

#print axioms mixing_cdf
#print axioms finite_dimensional_mixture

end NonLocalLib.Application.H3
