module

public import NonLocalLib.Application.H5PathPartsSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Recover both raw signed tests

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1705–1706 and 1717–1719.
DOI 10.1214/13-AOP905.
The Fubini argument for the occupation measure and the single-jump
compensation test now have the same nonnegative raw premise.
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

open Classical
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

omit [ProperSpace X] [BorelSpace X] in
theorem LevySystem.summable [IsFiniteMeasure P] (h : LevySystem P du K univ) :
    SummableMarks P du K := by
  rintro g hg ⟨_,hb⟩ ha
  exact (h.signed hg hb ha).1

omit [ProperSpace X] [BorelSpace X] in
theorem LevySystem.compensates [IsFiniteMeasure P] [SFinite du]
    (h : LevySystem P du K Z) : Compensates P du K Z := by
  rintro g hg ⟨_,hb⟩ ha
  obtain ⟨hi,he⟩ := h.signed hg hb ha
  exact he.trans (integral_prod _ hi)

#print axioms LevySystem.compensates

end NonLocalLib.Application.H5Path
