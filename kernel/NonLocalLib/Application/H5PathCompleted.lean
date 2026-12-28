module

public import NonLocalLib.Application.H5PathPhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Null augmentation of every operational field

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
Separate the coordinate-measurable events from the full completion,
which also contains arbitrary subsets of null sets. The latter allows
physical observation times with no chosen Borel representative.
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

variable {R : Path X → ℝ} {E : Set (Path X)}

@[instance_reducible]
def completedFlow (P : Measure (Path X)) (F : Flow X) : Flow X :=
  fun u => eventuallyMeasurableSpace (F u) (ae P)

@[instance_reducible]
def completeStop (P : Measure (Path X)) (F : Flow X) (T : Path X → ℝ)
    (h : Optional (completedFlow P F) T) :
    MeasurableSpace (NullMeasurableSpace (Path X) P) :=
  physical (completedFlow P F) T h

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.completed_cuts (hu : Usual F P)
    (h : Known (completedFlow P F) T B) (t : ℝ) :
    NullMeasurableSet (B ∩ {p | T p ≤ t}) P := by
  have he : B ∩ {p | T p ≤ t} =
      ⋃ n : ℕ, (B ∩ {p | T p ≤ t}) ∩ {p | epoch t p ≤ n} := by
    ext p
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun hp => let ⟨n,hn⟩ := exists_nat_ge (epoch t p); ⟨n,hp,hn⟩,
      fun ⟨_,hb,_⟩ => hb⟩
  rw [he]
  apply NullMeasurableSet.iUnion
  intro n
  obtain ⟨D,hd,hD⟩ := h t n
  exact ⟨D,hu.ambient _ _ hd,hD⟩

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.completed_ambient (hu : Usual F P) (h : Known (completedFlow P F) T B) :
    NullMeasurableSet B P := by
  have he : B = ⋃ n : ℕ, B ∩ {p | T p ≤ n} := by
    ext p
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun hp => let ⟨n,hn⟩ := exists_nat_ge (T p); ⟨n,hp,hn⟩,
      fun ⟨_,hb,_⟩ => hb⟩
  rw [he]
  exact NullMeasurableSet.iUnion fun n => hu.completed_cuts h n

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.completed_time (hu : Usual F P) (h : Optional (completedFlow P F) T) :
    AEMeasurable T P := by
  have h₀ : @Measurable (NullMeasurableSpace (Path X) P) ℝ _ _ T := by
    apply measurable_of_Iic
    intro t
    change NullMeasurableSet {p | T p ≤ t} P
    simpa only [univ_inter] using hu.completed_cuts h t
  exact (show NullMeasurable T P from h₀).aemeasurable

#print axioms Usual.completed_time

end NonLocalLib.Application.H5Path
