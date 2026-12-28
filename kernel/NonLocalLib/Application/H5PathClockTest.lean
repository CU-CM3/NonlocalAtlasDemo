module

public import NonLocalLib.Application.H5PathPassage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Measurability of the clock assumptions on càdlàg paths

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1704.
DOI 10.1214/13-AOP905.
The trace sigma field on càdlàg paths suffices to test strict
increase and absence of an upper bound. First infer weak monotonicity
by right limits. Two interior observations recover strict order.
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

open TopologicalSpace

def checkedClock (p : Path X) : Prop :=
  (∀ m n, denseSeq ℝ≥0 m < denseSeq ℝ≥0 n →
    (p (denseSeq ℝ≥0 m)).2 < (p (denseSeq ℝ≥0 n)).2) ∧
  ∀ k : ℕ, ∃ n, (k:ℝ) < (p (denseSeq ℝ≥0 n)).2

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem checked_iff (p : Path X) : Regular p ↔ checkedClock p := by
  classical
  have hd : Dense (range (denseSeq ℝ≥0)) := denseRange_denseSeq _
  constructor
  · intro h
    refine ⟨fun _ _ hmn => h.strict hmn,?_⟩
    intro k
    obtain ⟨u,hu⟩ := h.unbounded k
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := hd.exists_between (lt_add_one u)
    exact ⟨n,hu.trans (h.strict hn.1)⟩
  rintro ⟨h,hk⟩
  have hm : Monotone (fun u => (p u).2) := by
    intro u v huv
    rcases huv.eq_or_lt with he|he
    · rw [he]
    have hu := (p.property.right u).comp (from_right u)
    have hv := (p.property.right v).comp (from_right v)
    refine le_of_tendsto_of_tendsto hu.snd_nhds hv.snd_nhds ?_
    have ht := ((tendsto_nhdsWithin_iff.mp (from_right u)).1).eventually (Iio_mem_nhds he)
    filter_upwards [ht,(from_right v).eventually self_mem_nhdsWithin] with n hn hn'
    have hlt : timeAt false n u < timeAt false n v := lt_trans hn hn'
    simp only [timeAt,Bool.false_eq_true,false_and,ite_false] at hlt
    simp only [Function.comp_apply,timeAt,Bool.false_eq_true,false_and,ite_false]
    exact (h _ _ hlt).le
  refine ⟨⟨?_,?_⟩,p.property.right,p.property.left⟩
  · intro u v huv
    obtain ⟨_,⟨m,rfl⟩,hu,hv⟩ := hd.exists_between huv
    obtain ⟨_,⟨n,rfl⟩,hn,hn'⟩ := hd.exists_between hv
    exact lt_of_le_of_lt (hm hu.le) ((h _ _ hn).trans_le (hm hn'.le))
  intro t
  obtain ⟨k,ht⟩ := exists_nat_ge t
  obtain ⟨n,hn⟩ := hk k
  exact ⟨_,ht.trans_lt hn⟩

omit [ProperSpace X] [BorelSpace X] in
theorem regular_meas : MeasurableSet {p : Path X | Regular p} := by
  simp only [checked_iff,checkedClock,ofPred_and,ofPred_forall,ofPred_exists]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => ?_
    apply MeasurableSet.iInter
    intro _
    exact measurableSet_lt (slot_meas _).snd (slot_meas _).snd
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const (slot_meas _).snd

#print axioms regular_meas

end NonLocalLib.Application.H5Path
