module

public import NonLocalLib.Application.H5PathCompleted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Optional representatives and stopped information

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
For a completed optional time, take an almost surely equal Borel
representative. Its own optionality follows by completing each
observed cut. The same argument identifies the entire stopped field.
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

omit [ProperSpace X] [BorelSpace X] in
theorem cut_agrees (ht : T =ᵐ[P] R) (hb : B =ᵐ[P] E) (t : ℝ) (u : ℝ≥0) :
    ((B ∩ {p | T p ≤ t}) ∩ {p | epoch t p ≤ u}) =ᵐ[P]
    ((E ∩ {p | R p ≤ t}) ∩ {p | epoch t p ≤ u}) := by
  refine ae_eq_set_inter (ae_eq_set_inter hb ?_) .rfl
  filter_upwards [ht] with p hp
  exact Iff.of_eq (congrArg (fun x => x ≤ t) hp)

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.represent_known (hu : Usual F P)
    (h : Known (completedFlow P F) T B) (hr : Measurable R) (ht : T =ᵐ[P] R)
    (he : MeasurableSet E) (hb : B =ᵐ[P] E) : Known F R E := by
  intro t u
  obtain ⟨D,hd,hD⟩ := h t u
  have hm : Measurable (epoch (X:=X) t) := epoch_meas.comp (measurable_const.prodMk measurable_id)
  apply hu.null _ _ _ hd ((he.inter (measurableSet_le hr measurable_const)).inter
    (measurableSet_le hm measurable_const))
  exact (hD.symm.trans (cut_agrees ht hb t u))

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.represent_time (hu : Usual F P) (h : Optional (completedFlow P F) T) :
    ∃ R, Optional F R ∧ T =ᵐ[P] R := by
  have ht := hu.completed_time h
  exact ⟨ht.mk T,hu.represent_known h ht.measurable_mk ht.ae_eq_mk MeasurableSet.univ .rfl,
    ht.ae_eq_mk⟩

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.represent_field (hu : Usual F P)
    (ho : Optional (completedFlow P F) T) (hr : Optional F R) (ht : T =ᵐ[P] R) :
    completeStop P F T ho = eventuallyMeasurableSpace (physical F R hr) (ae P) := by
  apply le_antisymm
  · intro B hb
    change Known (completedFlow P F) T B at hb
    obtain ⟨E,he,hE⟩ := hu.completed_ambient hb
    exact ⟨E,hu.represent_known hb (hr.ambient hu) ht he hE,hE⟩
  rintro B ⟨E,he,hE⟩
  change Known F R E at he
  change Known (completedFlow P F) T B
  exact fun t u => ⟨_,he t u,cut_agrees ht hE t u⟩

#print axioms Usual.represent_field

end NonLocalLib.Application.H5Path
