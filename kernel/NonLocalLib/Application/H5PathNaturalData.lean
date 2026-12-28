module

public import NonLocalLib.Application.H5PathRightTests
public import NonLocalLib.Application.H5PathFellerData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Building the filtered space directly from the path laws

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1703 and 1715–1717.
DOI 10.1214/13-AOP905.
No raw optional-time identity, filtration or quasi-left continuity
is supplied to this construction. Both stopping properties follow
from the coordinate histories of the canonical Feller laws.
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

@[instance_reducible]
def filtration (L : Family X) (z : X × ℝ) := augmented (L z)

omit [ProperSpace X] in
theorem Canonical.data (hc : Canonical A L) (hm : Measurable L) :
    FellerData A L (filtration L) :=
  ⟨hm,fun z => (hc.laws z).prob,fun z => (hc.laws z).initial,hc.regular,
    fun _ => augmented_adapted _,fun _ => augmented_usual _,
    fun z => (hc.laws z).right_tests (hc.regular z)⟩

theorem Canonical.stopped_data (hc : Canonical A L) (hm : Measurable L) :
    Startwise L (filtration L) :=
  (hc.data hm).raw

#print axioms Canonical.stopped_data

end NonLocalLib.Application.H5Path
