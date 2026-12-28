module

public import NonLocalLib.Application.H5PathLawLeading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Usual conditions after completion

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
A right limit is tested by choosing a single ambient representative first. This avoids requiring simultaneous choices outside one null set over uncountably many times.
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

omit [ProperSpace X] [BorelSpace X] in
theorem completed_self {u : ℝ≥0} (h : MeasurableSet[F u] B) :
    MeasurableSet[completedFlow P F u] B :=
  ⟨_,h,.rfl⟩

omit [ProperSpace X] [BorelSpace X] in
theorem completed_change {u : ℝ≥0} {D : Set (Path X)}
    (h : MeasurableSet[completedFlow P F u] B) (he : B =ᵐ[P] D) :
    MeasurableSet[completedFlow P F u] D := by
  obtain ⟨E,hE,hB⟩ := h
  exact ⟨E,hE,he.symm.trans hB⟩

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.full_increasing (h : Usual F P) : Monotone (completedFlow P F) := by
  rintro u w hw B ⟨D,hD,hB⟩
  exact ⟨D,h.increasing hw _ hD,hB⟩

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.full_right (h : Usual F P)
    (ha : ∀ w, u < w → MeasurableSet[completedFlow P F w] B) :
    MeasurableSet[completedFlow P F u] B := by
  obtain ⟨D,hd,hD⟩ := ha _ (lt_add_one u)
  refine ⟨D,h.right _ _ ?_,hD⟩
  intro w hw
  obtain ⟨E,he,hE⟩ := ha w hw
  exact h.null _ _ _ he (h.ambient _ _ hd) (hE.symm.trans hD)

omit [ProperSpace X] [BorelSpace X] in
theorem completed_null (F : Flow X) (h : P B = 0) (u : ℝ≥0) :
    MeasurableSet[completedFlow P F u] B :=
  ⟨∅,@MeasurableSet.empty _ (F u),ae_eq_empty.mpr h⟩

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.full_ambient (h : Usual F P)
    (hB : Sees (completedFlow P F) (epoch t) B) : NullMeasurableSet B P := by
  have he : B = ⋃ n : ℕ, B ∩ {p | epoch t p ≤ n} := by
    ext p
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun hp => let ⟨n,hn⟩ := exists_nat_ge (epoch t p); ⟨n,hp,hn⟩,
      fun ⟨_,hb,_⟩ => hb⟩
  rw [he]
  apply NullMeasurableSet.iUnion
  intro n
  obtain ⟨E,hE,he⟩ := hB n
  exact ⟨E,h.ambient _ _ hE,he⟩

#print axioms Usual.full_right

end NonLocalLib.Application.H5Path
