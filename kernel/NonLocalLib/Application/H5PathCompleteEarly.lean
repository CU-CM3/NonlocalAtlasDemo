module

public import NonLocalLib.Application.H5PathCompleted
public import NonLocalLib.Application.H5PathBefore
public import NonLocalLib.Application.H5PathCompletionMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Completing the strictly pre-passage field

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1709–1710 and 1717–1719.
DOI 10.1214/13-AOP905.
The initial field contains every null modification after completion.
Consequently completing the raw filtration before taking F(U−)
gives the same sigma field as completing F(U−) itself.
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


variable {U V : Path X → ℝ≥0} {b : ℝ≥0}

omit [ProperSpace X] [BorelSpace X] in
theorem early_le (F : Flow X) (P : Measure (Path X)) (U : Path X → ℝ≥0) :
    early F U ≤ early (completedFlow P F) U := by
  apply MeasurableSpace.generateFrom_le
  rintro B (hb|⟨u,D,hd,rfl⟩)
  · exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨B,hb,.rfl⟩)
  exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨u,D,⟨D,hd,.rfl⟩,rfl⟩)

omit [ProperSpace X] [BorelSpace X] in
theorem early_complete (F : Flow X) (P : Measure (Path X)) (U : Path X → ℝ≥0) :
    early (completedFlow P F) U = eventuallyMeasurableSpace (early F U) (ae P) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro B (⟨D,hd,hD⟩|⟨u,D,⟨E,he,hE⟩,rfl⟩)
    · exact ⟨D,MeasurableSpace.measurableSet_generateFrom (Or.inl hd),hD⟩
    exact ⟨_,MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨u,E,he,rfl⟩),
      ae_eq_set_inter hE .rfl⟩
  rintro B ⟨E,he,hE⟩
  have hm (D : Set (Path X)) (hd : P D = 0) :
      MeasurableSet[early (completedFlow P F) U] D := by
    apply MeasurableSpace.measurableSet_generateFrom
    exact Or.inl ⟨∅,@MeasurableSet.empty _ (F 0),ae_eq_empty.mpr hd⟩
  obtain ⟨h₁,h₂⟩ := ae_eq_set.mp hE
  have heq : B = ((E \ (E \ B)) ∪ (B \ E)) := by
    ext p
    simp only [Set.mem_sdiff,mem_union]
    tauto
  rw [heq]
  exact ((early_le F P U _ he).diff (hm _ h₂)).union (hm _ h₁)

#print axioms early_complete

end NonLocalLib.Application.H5Path
