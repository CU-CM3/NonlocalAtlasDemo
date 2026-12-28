module

public import NonLocalLib.Application.H5PathNatural
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Right-continuous augmentation under a fixed starting law

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
A coordinate-measurable event belongs at u when, modulo the chosen
starting measure, it belongs to every natural field strictly after u.
The definition is indexed by the measure throughout.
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
def augmented (P : Measure (Path X)) (u : ℝ≥0) : Info X where
  MeasurableSet' B := MeasurableSet B ∧
    ∀ w, u < w → ∃ E, MeasurableSet[natural w] E ∧ B =ᵐ[P] E
  measurableSet_empty := ⟨MeasurableSet.empty,fun w _ => ⟨∅,@MeasurableSet.empty _ (natural w),.rfl⟩⟩
  measurableSet_compl B h := by
    refine ⟨h.1.compl,fun w hw => ?_⟩
    obtain ⟨E,he,hh⟩ := h.2 w hw
    exact ⟨Eᶜ,he.compl,ae_eq_set_compl_compl.mpr hh⟩
  measurableSet_iUnion f h := by
    refine ⟨MeasurableSet.iUnion fun i => (h i).1,fun w hw => ?_⟩
    choose E he hh using fun i => (h i).2 w hw
    refine ⟨⋃ i, E i,MeasurableSet.iUnion he,?_⟩
    filter_upwards [ae_all_iff.mpr hh] with p hp
    simp only [mem_iUnion]
    exact exists_congr hp

omit [ProperSpace X] [BorelSpace X] in
theorem augmented_adapted (P : Measure (Path X)) : Adapted (augmented P) := by
  intro u E he
  refine ⟨slot_meas _ he,fun w hw => ⟨_,?_,EventuallyEqSet.rfl⟩⟩
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨{u},fun _ => E,?_,fun _ => he,?_⟩
  · simpa only [Finset.mem_singleton,forall_eq] using hw.le
  ext p
  simp [strip]

omit [ProperSpace X] [BorelSpace X] in
theorem augmented_usual (P : Measure (Path X)) : Usual (augmented P) P := by
  constructor
  · intro u w huw B hb
    exact ⟨hb.1,fun t ht => hb.2 _ (huw.trans_lt ht)⟩
  · exact fun _ _ hb => hb.1
  · intro u B h
    refine ⟨(h (u+1) (lt_add_one u)).1,?_⟩
    intro w hw
    obtain ⟨v,hv,hv'⟩ := exists_between hw
    exact (h v hv).2 w hv'
  intro u B D hb hd he
  refine ⟨hd,?_⟩
  intro w hw
  obtain ⟨E,hE,hbE⟩ := hb.2 w hw
  exact ⟨E,hE,(show D =ᵐ[P] B from he.mono fun _ h => h.symm).trans hbE⟩

#print axioms augmented_usual

end NonLocalLib.Application.H5Path
