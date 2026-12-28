module

public import NonLocalLib.Application.H5PathMonitor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The natural filtration of coordinate histories

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1703 and 1715–1717.
DOI 10.1214/13-AOP905.
The finite rectangles observed up to u form a generating π-system.
Coordinates are adapted and each event is ambient measurable.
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

def prefixSets (u : ℝ≥0) : Set (Set (Path X)) :=
  {B | ∃ I D, (∀ i ∈ I, i ≤ u) ∧ (∀ i, MeasurableSet (D i)) ∧ B = strip I D}

@[instance_reducible]
def natural (u : ℝ≥0) : Info X := MeasurableSpace.generateFrom (prefixSets u)

omit [ProperSpace X] [BorelSpace X] in
theorem natural_ambient (u : ℝ≥0) :
    natural (X:=X) u ≤ (Subtype.instMeasurableSpace : Info X) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨I,D,_,hd,rfl⟩
  exact strip_meas _ hd

omit [ProperSpace X] [BorelSpace X] in
theorem natural_adapted : Adapted (natural (X:=X)) := by
  intro u B hb
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨{u},fun _ => B,by simp,fun _ => hb,?_⟩
  ext p
  simp [strip]

omit [ProperSpace X] [BorelSpace X] in
theorem prefix_system (u : ℝ≥0) : IsPiSystem (prefixSets (X:=X) u) := by
  classical
  rintro _ ⟨I,D,hi,hd,rfl⟩ _ ⟨K,G,hk,hg,rfl⟩ _
  let H := fun i => (if i ∈ I then D i else univ) ∩ (if i ∈ K then G i else univ)
  refine ⟨I ∪ K,H,?_,?_,?_⟩
  · intro i hm
    exact (Finset.mem_union.mp hm).elim (hi i) (hk i)
  · intro i
    unfold H
    exact MeasurableSet.inter (by split <;> simp [hd]) (by split <;> simp [hg])
  ext p
  simp only [strip,mem_inter_iff,mem_preimage,Set.mem_pi,Finset.mem_coe,Finset.mem_union]
  constructor
  · rintro ⟨hp,hp'⟩ i _
    unfold H
    constructor
    · by_cases hi' : i ∈ I
      · rw [ite_eq_left hi']
        exact hp i hi'
      rw [ite_eq_right hi']
      exact mem_univ _
    by_cases hk' : i ∈ K
    · rw [ite_eq_left hk']
      exact hp' i hk'
    rw [ite_eq_right hk']
    exact mem_univ _
  intro he
  unfold H at he
  exact ⟨fun i h => by simpa [h] using (he i (Or.inl h)).1,
    fun i h => by simpa [h] using (he i (Or.inr h)).2⟩

#print axioms prefix_system

end NonLocalLib.Application.H5Path
