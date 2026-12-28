module

public import NonLocalLib.Application.H5PathTranslation
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · A measurable inverse for the space–time clock

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1702–1704.
DOI 10.1214/13-AOP905.
A countable formula is measurable even off the paths used in the paper.
On each strictly increasing unbounded clock it equals (2.4).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} [TopologicalSpace X] {p : Path X} {u w : ℝ≥0} {t s c : ℝ}

open TopologicalSpace

def pick (n : ℕ) (t : ℝ) (p : Path X) : ℝ≥0 :=
  if (p (denseSeq ℝ≥0 n)).2 ≤ t then denseSeq ℝ≥0 n else 0

def epoch (t : ℝ) (p : Path X) : ℝ≥0 := ⨆ n, pick n t p

theorem epoch_meas [MeasurableSpace X] :
    Measurable (fun z : ℝ × Path X => epoch z.1 z.2) := by
  refine .iSup (fun n => ?_)
  exact Measurable.ite (measurableSet_le
    ((slot_meas (denseSeq ℝ≥0 n)).comp measurable_snd).snd measurable_fst)
    measurable_const measurable_const

structure Clock (p : Path X) : Prop where
  strict : StrictMono (fun u => (p u).2)
  unbounded : ∀ t : ℝ, ∃ u, t < (p u).2

theorem Clock.bounded (h : Clock p) (t : ℝ) :
    BddAbove (range fun n => pick n t p) := by
  obtain ⟨u,hu⟩ := h.unbounded t
  refine ⟨u,?_⟩
  rintro _ ⟨n,rfl⟩
  change pick n t p ≤ u
  rw [pick]
  split
  · next h₁ => exact (h.strict.lt_iff_lt.mp (h₁.trans_lt hu)).le
  · exact zero_le

theorem Clock.lower (h : Clock p) (hu : (p u).2 ≤ t) :
    u ≤ epoch t p := by
  by_contra! h₁
  obtain ⟨_,⟨n,rfl⟩,hl,hr⟩ := (show Dense (range (denseSeq ℝ≥0)) from denseRange_denseSeq _).exists_between h₁
  have hx := le_ciSup (h.bounded t) n
  have hy : (p (denseSeq ℝ≥0 n)).2 ≤ t := (h.strict hr).le.trans hu
  rw [pick,ite_eq_left hy] at hx
  exact hl.not_ge hx

theorem Clock.upper (h : Clock p) (hu : t < (p u).2) :
    epoch t p ≤ u := by
  apply ciSup_le
  intro n
  rw [pick]
  split
  · next h₁ => exact (h.strict.lt_iff_lt.mp (h₁.trans_lt hu)).le
  · exact zero_le

theorem Clock.first_passage (h : Clock p) (t : ℝ) :
    epoch t p = sInf {u : ℝ≥0 | 0 < u ∧ t < (p u).2} := by
  apply le_antisymm
  · obtain ⟨u,hu⟩ := h.unbounded t
    apply le_csInf
    · exact ⟨u+1,lt_of_le_of_lt zero_le (lt_add_one _),hu.trans (h.strict (lt_add_one _))⟩
    exact fun _ hz => h.upper hz.2
  by_contra! h₁
  obtain ⟨u,hl,hr⟩ := exists_between h₁
  have hx : t < (p u).2 := lt_of_not_ge (fun he => hl.not_ge (h.lower he))
  exact hr.not_ge (csInf_le (OrderBot.bddBelow _) (show u ∈
    {u : ℝ≥0 | 0 < u ∧ t < (p u).2} from ⟨(zero_le).trans_lt hl,hx⟩))

theorem shifted_epoch (t c : ℝ) (p : Path X) :
    epoch t (shift c p) = epoch (t-c) p := by
  unfold epoch
  apply iSup_congr
  intro n
  unfold pick
  exact if_congr (show (shift c p (denseSeq ℝ≥0 n)).2 ≤ t ↔
    (p (denseSeq ℝ≥0 n)).2 ≤ t-c from le_sub_iff_add_le.symm) rfl rfl

end NonLocalLib.Application.H5Path
