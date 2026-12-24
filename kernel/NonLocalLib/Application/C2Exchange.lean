module

public import NonLocalLib.Kernel.Exchange

/-!
# C2, abstract balance laws in §7.1

The transported field and time are fixed. Both scalar and vector outputs are allowed.
-/

public section

open NonLocalLib.Kernel.Exchange MeasureTheory Function

namespace NonLocalLib.Application.C2

variable {X E : Type*}

/-- Proposition 7.1, (7.4), (7.6)–(7.8), pp. 33–34. Disjoint additivity
in both slots and vanishing self-interaction imply action and reaction
even for overlapping regions. The abstract result uses (7.8) as stated.
To start with (7.5) instead, the second implication explicitly assumes
normalization at the empty set. -/
theorem regionalActionReaction [AddCommGroup E] (I : Set X → Set X → E)
    (h0 : ∀ A, I A A = 0) :
    (DisjointAdditive I → ∀ A B, I A B + I B A = 0) ∧
    (Valuation I → Normalized I → ∀ A B, I A B + I B A = 0) :=
  ⟨fun ha => cancel ha h0, fun hv hn => cancel (hv.disjoint_iff.mpr hn) h0⟩

#print axioms regionalActionReaction

/-- Proposition 7.2, (7.5) and (7.8), p. 34. For a two-sided valuation
the two disjoint union formulas are equivalent to vanishing interaction
with the empty set. This makes the normalization assumption explicit.
For an integrable oriented kernel both formulas and the normalization
are proved directly for measurable regions, without assuming symmetry. -/
theorem regionalAdditivity [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Set X → Set X → E) (hv : Valuation I)
    (μ : Measure X) [SFinite μ] (q : X → X → E)
    (hq : Integrable (uncurry q) (μ.prod μ)) :
    (DisjointAdditive I ↔ Normalized I) ∧ Normalized (flux μ q) ∧
    ∀ A B C, Disjoint A B → MeasurableSet B →
      flux μ q (A ∪ B) C = flux μ q A C + flux μ q B C ∧
        flux μ q C (A ∪ B) = flux μ q C A + flux μ q C B :=
  ⟨hv.disjoint_iff, flux_normalized, fun _ _ C hd hB => flux_disjoint hq hd hB C⟩

#print axioms regionalAdditivity

-- claim: C2-P7.1@2
/-- Proposition 7.1 under the two printed conditions (7.4) and (7.8).
The regions may overlap. The argument does not use Proposition 7.2. -/
theorem printedActionReaction [AddCommGroup E] (I : Set X → Set X → E)
    (h0 : ∀ A, I A A = 0) (ha : DisjointAdditive I) :
    ∀ A B, I A B + I B A = 0 :=
  cancel ha h0

#print axioms printedActionReaction

-- claim: C2-P7.2@2
/-- Atlas revision of Proposition 7.2. Add the two empty-region conditions
to (7.4)–(7.5). The conclusion already follows without using (7.4). -/
theorem normalizedDisjointUnion [AddCommGroup E] (I : Set X → Set X → E)
    (_h0 : ∀ A, I A A = 0) (hv : Valuation I) (hn : Normalized I) :
    DisjointAdditive I :=
  hv.disjoint_iff.mpr hn

#print axioms normalizedDisjointUnion

end NonLocalLib.Application.C2
