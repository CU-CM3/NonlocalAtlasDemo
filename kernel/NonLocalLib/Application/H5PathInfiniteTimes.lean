module

public import NonLocalLib.Application.H5PathCappedLaw
public import NonLocalLib.Application.H5PathCappedLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Strong Markov property up to the finite part of any optional time

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
Lemma A.1 uses stopping times taking infinity off an event. For this convention both the conditional expectation and the quasi-left-continuity assertions are localized to finite observations, without selecting an observation at infinity.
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

theorem FullData.extended_strong (h : FullData A L J)
    (hu : CutTime (observed h z) U) (hd : 0 ≤ d)
    (hg : Measurable g) (hb : ∀ y, |g y| ≤ C) :
    ∀ᵐ p ∂(L z).completion, U (rawMap (L z) p) ≠ ⊤ →
      (L z).completion[outcome g d (readTime U) ∘ rawMap (L z) |
        extendedInfo (L z) (observed h z) U hu] p =
      transition L (readTime U (rawMap (L z) p)) (readTime U (rawMap (L z) p)+d) g
        (leading (readTime U (rawMap (L z) p)) (rawMap (L z) p)) := by
  have he := ae_all_iff.mpr (fun n : ℕ => h.capped_strong hu hd hg hb n)
  filter_upwards [he] with p hp hf
  obtain ⟨n,hn⟩ := finite_level hf
  exact hp n hn

theorem FullData.all_times (h : FullData A L J)
    (hu : CutTime (observed h z) U) :
    (∀ (g : X × ℝ≥0 → ℝ) (C d : ℝ), 0 ≤ d → Measurable g → (∀ y, |g y| ≤ C) →
      ∀ᵐ p ∂(L z).completion, U (rawMap (L z) p) ≠ ⊤ →
        (L z).completion[outcome g d (readTime U) ∘ rawMap (L z) |
          extendedInfo (L z) (observed h z) U hu] p =
        transition L (readTime U (rawMap (L z) p)) (readTime U (rawMap (L z) p)+d) g
          (leading (readTime U (rawMap (L z) p)) (rawMap (L z) p))) ∧
    (∀ (S : ℕ → Extended X), (∀ n, CutTime (observed h z) (S n)) →
      (∀ᵐ p ∂L z, Monotone (fun n => S n p) ∧ IsLUB (range (fun n => S n p)) (U p)) →
      ∀ᵐ p ∂L z, U p ≠ ⊤ →
        Tendsto (fun n => leading (readTime (S n) p) p) atTop
          (𝓝 (leading (readTime U p) p))) :=
  ⟨fun _ _ _ hd hg hb => h.extended_strong hu hd hg hb,
    fun _ hs hw => h.extended_quasi hs hu hw⟩

#print axioms FullData.extended_strong
#print axioms FullData.all_times

end NonLocalLib.Application.H5Path
