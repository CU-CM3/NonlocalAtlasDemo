module

public import NonLocalLib.Application.H5PathHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · A given complete operational filtration

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
Start from any complete right-continuous operational filtration on the completed canonical space. Intersect with the raw coordinate sigma field, then show that completion recovers the given filtration.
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

structure FullConditions (F : Flow X) (P : Measure (Path X)) : Prop where
  increasing : Monotone F
  ambient : ∀ u B, MeasurableSet[F u] B → NullMeasurableSet B P
  right : ∀ u B, (∀ w, u < w → MeasurableSet[F w] B) → MeasurableSet[F u] B
  complete : ∀ B, P B = 0 → ∀ u, MeasurableSet[F u] B

@[instance_reducible]
def coreFlow (F : Flow X) : Flow X :=
  fun u => F u ⊓ Subtype.instMeasurableSpace

omit [ProperSpace X] [BorelSpace X] in
theorem FullConditions.change (h : FullConditions F P)
    {D : Set (Path X)} (hb : MeasurableSet[F u] B) (he : B =ᵐ[P] D) :
    MeasurableSet[F u] D := by
  obtain ⟨h₁,h₂⟩ := ae_eq_set.mp he
  have heq : D = (B \ (B \ D)) ∪ (D \ B) := by
    ext p
    simp only [mem_union,Set.mem_sdiff]
    tauto
  rw [heq]
  exact (hb.diff (h.complete _ h₁ _)).union (h.complete _ h₂ _)

omit [ProperSpace X] [BorelSpace X] in
theorem FullConditions.usual (h : FullConditions F P) : Usual (coreFlow F) P := by
  constructor
  · exact fun _ _ hw _ hb => ⟨h.increasing hw _ hb.1,hb.2⟩
  · exact fun _ _ hb => hb.2
  · exact fun u _ hw => ⟨h.right _ _ fun _ h' => (hw _ h').1,(hw _ (lt_add_one u)).2⟩
  exact fun _ _ _ hb hd he => ⟨h.change hb.1 he,hd⟩

omit [ProperSpace X] [BorelSpace X] in
theorem FullConditions.recovered (h : FullConditions F P) :
    completedFlow P (coreFlow F) = F := by
  funext u
  apply le_antisymm
  · rintro B ⟨D,hD,he⟩
    exact h.change hD.1 he.symm
  intro B hb
  obtain ⟨D,hd,hD⟩ := h.ambient _ _ hb
  exact ⟨D,⟨h.change hb hD,hd⟩,hD⟩

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.full (h : Usual F P) : FullConditions (completedFlow P F) P := by
  refine ⟨h.full_increasing,?_,fun _ _ hr => h.full_right hr,
    fun _ hb u => completed_null _ hb u⟩
  rintro u B ⟨D,hd,hD⟩
  exact ⟨D,h.ambient _ _ hd,hD⟩

#print axioms FullConditions.recovered

end NonLocalLib.Application.H5Path
