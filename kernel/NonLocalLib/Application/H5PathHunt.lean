module

public import NonLocalLib.Application.H5PathTransitionBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The leading Hunt process

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
The hypothesis FullData concerns the original operational process. In particular its Markov tests concern deterministic times and C₀ functions only. Here the test functions are arbitrary bounded Borel functions on the space of positions and nonnegative residuals. Optional times are real valued.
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

-- claim: H5-t3-1@1
/-- Theorem 3.1. For the given complete right-continuous operational filtration, the time-changed filtration is usual. The leading pair has càdlàg paths, is adapted and quasi-left-continuous, and satisfies the strong Markov identity. The transition probabilities and their operators satisfy the Chapman–Kolmogorov identities. -/
theorem hunt31 (h : FullData A L J) :
    (∀ z t B, MeasurableSet[observed h z t] B ↔ Sees (J z) (epoch t) B) ∧
    (∀ z, CompleteHistory (L z) (observed h z)) ∧
    (∀ z t, Measurable[observed h z t] (leading t)) ∧
    (∀ z, ∀ᵐ p ∂L z, WithLimits p ∧
      ∀ t, ((leading t p).2 : ℝ) = (pair false t p).2) ∧
    (∀ z, LeftContinuousAtLimits (observed h z) (L z)) ∧
    Measurable (fun y : (ℝ × ℝ) × (X × ℝ≥0) => moveLaw L y.1.1 y.1.2 y.2) ∧
    (∀ s t y, IsProbabilityMeasure (moveLaw L s t y)) ∧
    (∀ s y, moveLaw L s s y = Measure.dirac y) ∧
    (∀ a s t, a ≤ s → s ≤ t → ∀ y, (moveLaw L a s y).bind (moveLaw L s t) =
      moveLaw L a t y) ∧
    (∀ s t y, transition L s t (fun _ => 1) y = 1) ∧
    ∀ (g : X × ℝ≥0 → ℝ) (C : ℝ), Measurable g → (∀ y, |g y| ≤ C) →
    Measurable (fun y : (ℝ × ℝ) × (X × ℝ≥0) => transition L y.1.1 y.1.2 g y.2) ∧
    (∀ s t y, |transition L s t g y| ≤ C) ∧
    (∀ s t y, transition L s t g y = ∫ q, g q ∂moveLaw L s t y) ∧
    (∀ s y, transition L s s g y = g y) ∧
    (∀ a s t, a ≤ s → s ≤ t → ∀ y, transition L a s (transition L s t g) y =
      transition L a t g y) ∧
    ∀ z T (ht : Time (observed h z) T) d, 0 ≤ d →
    (L z).completion[(fun p => g (leading (T p+d) p)) ∘ rawMap (L z) | fieldAt h z T ht]
      =ᵐ[(L z).completion] (fun p => transition L (T p) (T p+d) g
        (leading (T p) p)) ∘ rawMap (L z) := by
  have hf := h.raw
  have hc := hf.canonical
  refine ⟨h.observed_iff,hf.history_usual,hf.state_meas,?_,hf.positive_quasi,
    hf.move_meas,hc.move_prob,hf.move_diagonal,fun _ _ _ ha hs => hf.move_bind ha hs,
    hc.transition_one,?_⟩
  · exact fun z => (h.regular z).mono fun _ hp => ⟨hp.withLimits,hp.leading_snd⟩
  intro g C hg hb
  exact ⟨hf.transition_meas hg,hf.transition_bound hb,fun s t y => move_apply _ _ _ _ hg,
    hc.transition_now g,fun _ _ _ ha hs => hf.transition_comp ha hs hg hb,
    fun _ _ ht _ hd => hf.positive_strong ht hd hg hb⟩

#print axioms hunt31

end NonLocalLib.Application.H5Path
