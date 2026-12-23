module

public import NonlocalKernel.Exchange

/-!
# C2, abstract balance laws in §7.1

The transported field and time are fixed. Both scalar and vector outputs are allowed.
-/

public section

open NonlocalKernel.Exchange MeasureTheory Function

namespace Applications.C2

variable {X E : Type*}

-- claim: C2-P7.1@1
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

-- claim: C2-P7.2@1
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

end Applications.C2
