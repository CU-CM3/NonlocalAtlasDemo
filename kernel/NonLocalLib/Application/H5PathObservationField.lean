module

public import NonLocalLib.Application.H5PathOperationalLaw
public import NonLocalLib.Application.H5PathPositiveStrong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The field at an optional observation time

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
Both the observed filtration and the stopped field are expressed directly as cuts. The first agrees with the original completed field at the inverse clock.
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
def observed (h : FullData A L J) (z : X × ℝ) :=
  history h.raw z

omit [ProperSpace X] in
theorem FullData.observed_iff (h : FullData A L J) (z : X × ℝ) (t : ℝ) (B : Set (Path X)) :
    MeasurableSet[observed h z t] B ↔ Sees (J z) (epoch t) B := by
  change Sees (completedFlow (L z) (coreFlow (J z))) (epoch t) B ↔ _
  rw [(h.usual z).recovered]

@[instance_reducible]
def fieldAt (h : FullData A L J) (z : X × ℝ) (T : Path X → ℝ)
    (ht : Time (observed h z) T) : MeasurableSpace (NullMeasurableSpace (Path X) (L z)) :=
  atTime h.raw z T ht

omit [ProperSpace X] in
theorem FullData.fieldAt_iff (h : FullData A L J) (z : X × ℝ) (T : Path X → ℝ)
    (ht : Time (observed h z) T) (B : Set (Path X)) :
    MeasurableSet[fieldAt h z T ht] (rawMap (L z) ⁻¹' B) ↔
    ∀ t, MeasurableSet[observed h z t] (B ∩ {p | T p ≤ t}) := Iff.rfl

omit [ProperSpace X] in
theorem FullData.optional_iff (h : FullData A L J) (z : X × ℝ) (T : Path X → ℝ) :
    Time (observed h z) T ↔ Optional (J z) T := by
  simp only [Time,h.observed_iff,Optional,Known,univ_inter]

#print axioms FullData.observed_iff
#print axioms FullData.optional_iff

end NonLocalLib.Application.H5Path
