module

public import NonLocalLib.Application.H5PathPhysicalRight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The filtration of observations

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
Each time section of the physical filtration is the completed field of the inverse epoch. The events defining a physical optional time are exactly its lower cuts.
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
def history (h : FellerData A L J) (z : X × ℝ) (t : ℝ) : Info X where
  MeasurableSet' B := Sees (completedFlow (L z) (J z)) (epoch t) B
  measurableSet_empty := fun _ => by simp
  measurableSet_compl B hb := by
    intro u
    have he : MeasurableSet[completedFlow (L z) (J z) u] {p | epoch t p ≤ u} :=
      completed_self ((h.usual z).epoch_stops (h.adapted z) (h.regular z) t u)
    have heq : Bᶜ ∩ {p | epoch t p ≤ u} =
        {p | epoch t p ≤ u} \ (B ∩ {p | epoch t p ≤ u}) := by
      ext p
      simp only [mem_inter_iff,mem_compl_iff,Set.mem_sdiff]
      tauto
    rw [heq]
    exact he.diff (hb u)
  measurableSet_iUnion f hf := by
    intro u
    rw [iUnion_inter]
    exact MeasurableSet.iUnion fun i => hf i u

structure CompleteHistory (P : Measure (Path X)) (H : ℝ → Info X) : Prop where
  increasing : Monotone H
  ambient : ∀ t B, MeasurableSet[H t] B → NullMeasurableSet B P
  right : ∀ t B, (∀ s, t < s → MeasurableSet[H s] B) → MeasurableSet[H t] B
  complete : ∀ B, P B = 0 → ∀ t, MeasurableSet[H t] B

omit [ProperSpace X] [BorelSpace X] in
theorem FellerData.history_usual (h : FellerData A L J) (z : X × ℝ) :
    CompleteHistory (L z) (history h z) := by
  have hu := h.usual z
  have ha := h.adapted z
  have hr := h.regular z
  exact ⟨fun _ _ hst _ hb => hu.sees_mono ha hr hst hb,fun _ _ hb => hu.full_ambient hb,
    fun _ _ hb => hu.sees_right ha hr hb,fun _ hb t => sees_null _ hb t⟩

omit [ProperSpace X] [BorelSpace X] in
theorem FellerData.isOptional (h : FellerData A L J)
    (ht : ∀ t, MeasurableSet[history h z t] {p | T p ≤ t}) :
    Optional (completedFlow (L z) (J z)) T := by
  intro t
  rw [univ_inter]
  exact ht t

#print axioms FellerData.history_usual

end NonLocalLib.Application.H5Path
