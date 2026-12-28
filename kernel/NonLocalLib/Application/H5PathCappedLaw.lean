module

public import NonLocalLib.Application.H5PathReadingTime
public import NonLocalLib.Application.H5PathLocalCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The stopped identity on every finite cut

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
On the event that the observation has occurred by a horizon, the capped process and the original process agree. Use equality of the conditioning fields on this event to transfer the conditional identity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {f : Payoff X} {C : ℝ}

variable {F : Flow X} {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}


variable {J : X × ℝ → Flow X}

variable {U : Extended X} {g : X × ℝ≥0 → ℝ}

omit [ProperSpace X] in
theorem FullData.cap_meas (h : FullData A L J) (hu : CutTime (observed h z) U) (t : ℝ) :
    Measurable (capTime U t ∘ rawMap (L z)) := by
  apply measurable_of_Iic
  intro s
  change NullMeasurableSet {p | capTime U t p ≤ s} (L z)
  exact (h.raw.history_usual z).ambient s _ (hu.finite t s)

omit [ProperSpace X] in
theorem FullData.cap_event (h : FullData A L J) (hu : CutTime (observed h z) U) (t : ℝ) :
    MeasurableSet[fieldAt h z (capTime U t) (hu.finite t)]
      (rawMap (L z) ⁻¹' {p | U p ≤ (t : WithTop ℝ)}) := by
  have he : MeasurableSet[extendedInfo (L z) (observed h z) U hu]
      (rawMap (L z) ⁻¹' univ) := by rw [preimage_univ]; exact .univ
  simpa only [univ_inter] using h.capped_trace hu t univ he

theorem FullData.capped_strong (h : FullData A L J)
    (hu : CutTime (observed h z) U) (hd : 0 ≤ d)
    (hg : Measurable g) (hb : ∀ y, |g y| ≤ C) (t : ℝ) :
    ∀ᵐ p ∂(L z).completion, U (rawMap (L z) p) ≤ (t : WithTop ℝ) →
      (L z).completion[outcome g d (readTime U) ∘ rawMap (L z) |
        extendedInfo (L z) (observed h z) U hu] p =
      transition L (readTime U (rawMap (L z) p)) (readTime U (rawMap (L z) p)+d) g
        (leading (readTime U (rawMap (L z) p)) (rawMap (L z) p)) := by
  have := h.prob z
  have : IsFiniteMeasure (L z).completion := ⟨measure_lt_top (L z) univ⟩
  have hi := outcome_integrable (h.cap_meas hu t) hg hb d
  have hj := outcome_integrable (hu.read_meas (h.raw.history_usual z)) hg hb d
  have he := local_condition (h.capped_le hu t) (extended_le _ _) (h.cap_event hu t)
    (fun B hb' => h.capped_trace hu t B hb') hi hj
    (fun p hp => by
      have ht : capTime U t (rawMap (L z) p) = readTime U (rawMap (L z) p) :=
        capAt_eq hp
      simp only [Function.comp_apply,outcome,ht])
  have hh := h.raw.positive_strong (hu.finite t) hd hg hb
  filter_upwards [he,hh] with p hp hp' ht
  have he' : capTime U t (rawMap (L z) p) = readTime U (rawMap (L z) p) :=
    capAt_eq ht
  refine (hp ht).symm.trans ?_
  simp only [Function.comp_apply,he'] at hp'
  exact hp'

#print axioms FullData.capped_strong

end NonLocalLib.Application.H5Path
