module

public import NonLocalLib.Application.H5PathFullPaths
public import NonLocalLib.Application.H5PathNaturalData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Hunt properties of the leading pair

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702, 1708–1709 and 1715–1717.
DOI 10.1214/13-AOP905.
The canonical path laws give both raw stopping properties. Build
the natural filtration, take its right limits and complete separately
under each starting law. The observations may use the full completed
fields, including arbitrary subsets of null sets.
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

@[instance_reducible]
def full (L : Family X) (z : X × ℝ) := completedFlow (L z) (filtration L z)

-- claim: H5-t3-1@1
/-- Theorem 3.1 for the completed canonical filtration and real-valued optional times. Derive both raw stopping properties, the residual transition laws, strong Markov identity and regularity of the observed paths. -/
theorem leading31 (hc : Canonical A L) (hm : Measurable L) (ho : Optional (full L z) T)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ y, |Function.uncurry f y| ≤ C)
    (hd : 0 ≤ d) :
    (∀ s t, Measurable (Function.uncurry (residual (start L false) s t f)) ∧
      ∀ y, |Function.uncurry (residual (start L false) s t f) y| ≤ C) ∧
    (∀ a s t : ℝ, a ≤ s → s ≤ t → ∀ x r, 0 ≤ r →
      residual (start L false) a t (fun _ _ => 1) x r = 1 ∧
      residual (start L false) a s (residual (start L false) s t f) x r =
        residual (start L false) a t f x r) ∧
    (L z).completion[later T d f ∘ rawMap (L z) | completeStop (L z) (filtration L z) T ho]
      =ᵐ[(L z).completion] (predict L T d f ∘ rawMap (L z)) ∧
    (∀ t D, MeasurableSet D → Sees (full L z) (epoch t) (pair false t ⁻¹' D)) ∧
    (∀ᵐ p ∂L z, LeadingRegular p) ∧ AlongOptional (full L z) (L z) := by
  have h := hc.data hm
  exact ⟨fun _ _ => ⟨h.residual_meas hf _ _,h.residual_bound hb _ _⟩,
    fun _ _ _ ha hs x _ hr => h.raw.residual hc hf hb ha hs x hr,
    h.completed ho hf hb hd,fun t _ hD => h.leading_adapted _ t hD,
    (h.regular z).mono fun _ e => e.leading_paths,h.augmented_quasi z⟩

#print axioms leading31

end NonLocalLib.Application.H5Path
