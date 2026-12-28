module

public import NonLocalLib.Application.H5PathTruncated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Information at an extended optional time

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
On the event that the observation time has arrived by a finite horizon, the original and capped stopped fields have exactly the same trace.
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

variable {H : ℝ → Info X} {U : Extended X}

@[instance_reducible]
def largeInfo (P : Measure (Path X)) (H : ℝ → Info X) (U : Extended X)
    (h : CutTime H U) : Info X where
  MeasurableSet' B := NullMeasurableSet B P ∧
    ∀ t : ℝ, MeasurableSet[H t] (B ∩ {p | U p ≤ (t : WithTop ℝ)})
  measurableSet_empty := ⟨MeasurableSet.empty.nullMeasurableSet,fun _ => by simp⟩
  measurableSet_compl B hb := by
    refine ⟨hb.1.compl,fun t => ?_⟩
    have he : Bᶜ ∩ {p | U p ≤ (t : WithTop ℝ)} =
        {p | U p ≤ (t : WithTop ℝ)} \ (B ∩ {p | U p ≤ (t : WithTop ℝ)}) := by
      ext p
      simp only [mem_inter_iff,mem_compl_iff,Set.mem_sdiff]
      tauto
    rw [he]
    exact (h t).diff (hb.2 t)
  measurableSet_iUnion f hf := by
    refine ⟨NullMeasurableSet.iUnion fun i => (hf i).1,?_⟩
    intro t
    rw [iUnion_inter]
    exact MeasurableSet.iUnion fun i => (hf i).2 t

@[instance_reducible]
def extendedInfo (P : Measure (Path X)) (H : ℝ → Info X) (U : Extended X)
    (h : CutTime H U) : MeasurableSpace (NullMeasurableSpace (Path X) P) :=
  largeInfo P H U h

omit [ProperSpace X] [BorelSpace X] in
theorem extended_le (P : Measure (Path X)) (h : CutTime H U) :
    extendedInfo P H U h ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace (Path X) P)) :=
  fun _ hb => hb.1

omit [ProperSpace X] in
theorem FullData.capped_le (h : FullData A L J) (hu : CutTime (observed h z) U) (t : ℝ) :
    fieldAt h z (capTime U t) (hu.finite t) ≤ extendedInfo (L z) (observed h z) U hu := by
  change (physical (completedFlow (L z) (coreFlow (J z))) (capTime U t)
    (h.raw.isOptional (hu.finite t))) ≤ largeInfo (L z) (observed h z) U hu
  intro B hb
  change Known (completedFlow (L z) (coreFlow (J z))) (capTime U t) B at hb
  refine ⟨(h.raw.usual z).completed_ambient hb,?_⟩
  intro s
  have hc : MeasurableSet[observed h z s] (B ∩ {p | capTime U t p ≤ s}) := hb s
  rw [capped_cut] at hc
  split at hc
  · rw [inter_univ] at hc
    exact hc.inter (hu s)
  exact hc

omit [ProperSpace X] in
theorem FullData.capped_trace (h : FullData A L J) (hu : CutTime (observed h z) U)
    (t : ℝ) (B : Set (Path X))
    (hb : MeasurableSet[extendedInfo (L z) (observed h z) U hu] (rawMap (L z) ⁻¹' B)) :
    MeasurableSet[fieldAt h z (capTime U t) (hu.finite t)]
      (rawMap (L z) ⁻¹' (B ∩ {p | U p ≤ (t : WithTop ℝ)})) := by
  apply (h.fieldAt_iff _ _ _ _).mpr
  intro s
  rw [capped_cut]
  split
  · next ht =>
      rw [inter_univ]
      exact (h.raw.history_usual z).increasing ht _ (hb.2 t)
  next ht =>
    have hs : {p | U p ≤ (s : WithTop ℝ)} ⊆ {p | U p ≤ (t : WithTop ℝ)} :=
      fun _ hp => hp.trans (WithTop.coe_le_coe.mpr (le_of_not_ge ht))
    rw [inter_assoc,inter_eq_right.mpr hs]
    exact hb.2 s

#print axioms FullData.capped_trace

end NonLocalLib.Application.H5Path
