module

public import NonLocalLib.Application.H5PathFuture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Moving a stopping time through first passage

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1708–1709 and 1715.
DOI 10.1214/13-AOP905.
Lemma A.1. For an event known at the physical stopping time T,
use rational witnesses below D(v), then let v decrease to u.
This includes the case T = D(u), even at atoms.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {p : Path X} {q : ℝ}

abbrev Info (X : Type*) [TopologicalSpace X] := MeasurableSpace (Path X)
abbrev Flow (X : Type*) [TopologicalSpace X] := ℝ≥0 → Info X

def Sees (F : Flow X) (U : Path X → ℝ≥0) (B : Set (Path X)) : Prop :=
  ∀ u, MeasurableSet[F u] (B ∩ {p | U p ≤ u})

def Stopping (F : Flow X) (U : Path X → ℝ≥0) : Prop :=
  ∀ u, MeasurableSet[F u] {p | U p ≤ u}

def Known (F : Flow X) (T : Path X → ℝ) (B : Set (Path X)) : Prop :=
  ∀ t, Sees F (epoch t) (B ∩ {p | T p ≤ t})

def Optional (F : Flow X) (T : Path X → ℝ) : Prop := Known F T univ

def run (T : Path X → ℝ) (p : Path X) := epoch (T p) p

structure Usual (F : Flow X) (P : Measure (Path X)) : Prop where
  increasing : Monotone F
  ambient : ∀ u, F u ≤ (inferInstance : MeasurableSpace (Path X))
  right : ∀ u B, (∀ w, u < w → MeasurableSet[F w] B) → MeasurableSet[F u] B
  null : ∀ u B D, MeasurableSet[F u] B → MeasurableSet D →
    (∀ᵐ p ∂P, p ∈ B ↔ p ∈ D) → MeasurableSet[F u] D

variable {F : Flow X} {T : Path X → ℝ} {B : Set (Path X)}

omit [ProperSpace X] [BorelSpace X] in
theorem run_meas (ht : Measurable T) : Measurable (run T) :=
  epoch_meas.comp (ht.prodMk measurable_id)

def witnessed (T : Path X → ℝ) (B : Set (Path X)) (w : ℝ≥0) :=
  ⋃ a : ℚ, (B ∩ {p | T p ≤ (a : ℝ)}) ∩ {p | epoch a p ≤ w}

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.witness (h : Regular p) (T : Path X → ℝ) (B : Set (Path X)) (u : ℝ≥0) :
    p ∈ witnessed T B u ↔ p ∈ B ∧ T p < (p u).2 ∨ p ∈ B ∧ T p = (p u).2 ∧
      ∃ a : ℚ, T p = a := by
  simp only [witnessed,mem_iUnion,mem_inter_iff,mem_ofPred_eq,h.epoch_le]
  constructor
  · rintro ⟨a,⟨hb,ht⟩,ha⟩
    rcases (ht.trans ha).eq_or_lt with he|he
    · exact Or.inr ⟨hb,he,a,le_antisymm ht (ha.trans he.ge)⟩
    exact Or.inl ⟨hb,he⟩
  rintro (⟨hb,ht⟩|⟨hb,ht,a,ha⟩)
  · obtain ⟨a,ha,ha'⟩ := exists_rat_btwn ht
    exact ⟨a,⟨hb,ha.le⟩,ha'.le⟩
  exact ⟨a,⟨hb,ha.le⟩,ha.ge.trans ht.le⟩

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.lift (hu : Usual F P) (hr : ∀ᵐ p ∂P, Regular p)
    (ht : Measurable T) (hb : MeasurableSet B) (h : Known F T B) :
    Sees F (run T) B := by
  intro u
  apply hu.right
  intro w hw
  let g := fun n => timeAt false n u
  have hg : Tendsto g atTop (𝓝 u) := (tendsto_nhdsWithin_iff.mp (from_right u)).1
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hg.eventually (Iio_mem_nhds hw))
  have he : ∀ᵐ p ∂P, p ∈ (⋂ n, witnessed T B (g (n+m))) ↔ p ∈ B ∩ {p | run T p ≤ u} := by
    filter_upwards [hr] with p hp
    simp only [mem_iInter,mem_inter_iff,mem_ofPred_eq,run,hp.epoch_le]
    constructor
    · intro hv
      have step (n : ℕ) : p ∈ B ∧ T p ≤ (p (g (n+m))).2 := by
        rcases (hp.witness T B _).mp (hv n) with ⟨hb',ht'⟩|⟨hb',ht',_⟩
        · exact ⟨hb',ht'.le⟩
        exact ⟨hb',ht'.le⟩
      have hc := ((hp.right u).comp (from_right u)).comp (tendsto_add_atTop_nat m)
      exact ⟨(step 0).1,ge_of_tendsto' hc.snd_nhds fun n => (step n).2⟩
    rintro ⟨hb',ht'⟩ n
    have hi : u < g (n+m) ∧ g (n+m) < u + delta (n+m) := time_bounds false _ _
    exact (hp.witness _ _ _).mpr (Or.inl ⟨hb',ht'.trans_lt (hp.strict hi.1)⟩)
  refine hu.null _ _ _ ?_ (hb.inter (measurableSet_le (run_meas ht) measurable_const)) he
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro a
  exact hu.increasing (le_of_lt (hm (n+m) (Nat.le_add_left _ _))) _ (h a _)

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.stops (hu : Usual F P) (hr : ∀ᵐ p ∂P, Regular p)
    (ht : Measurable T) (h : Optional F T) : Stopping F (run T) := by
  intro u
  simpa only [univ_inter] using hu.lift hr ht MeasurableSet.univ h u

#print axioms Usual.stops

end NonLocalLib.Application.H5Path
