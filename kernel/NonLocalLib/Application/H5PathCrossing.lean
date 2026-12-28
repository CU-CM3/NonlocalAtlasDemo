module

public import NonLocalLib.Application.H5PathPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · First-passage inequalities and endpoint conventions

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1702–1705 and 1715–1716.
DOI 10.1214/13-AOP905.
The strictly increasing clock may jump across the observation
instant or hit it exactly. The inequalities include both cases.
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

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Clock.before_lt (h : Clock p) (hu : u < epoch t p) : (p u).2 < t := by
  obtain ⟨v,hv,hv'⟩ := exists_between hu
  exact (h.strict hv).trans_le (le_of_not_gt fun h₁ => hv'.not_ge (h.upper h₁))

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Clock.after_lt (h : Clock p) (hu : epoch t p < u) : t < (p u).2 :=
  lt_of_not_ge fun h₁ => hu.not_ge (h.lower h₁)

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Clock.mono (h : Clock p) (hs : s ≤ t) : epoch s p ≤ epoch t p := by
  by_contra! h'
  obtain ⟨v,hv,hv'⟩ := exists_between h'
  exact hs.not_gt ((h.after_lt hv).trans (h.before_lt hv'))

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Clock.continuous (h : Clock p) : Continuous (fun t => epoch t p) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr
    obtain ⟨b,hb,hb'⟩ := exists_between hr
    filter_upwards [Ioi_mem_nhds (h.before_lt hb')] with t ht
    exact hb.trans_le (h.lower (le_of_lt ht))
  intro r hr
  obtain ⟨b,hb,hb'⟩ := exists_between hr
  filter_upwards [Iio_mem_nhds (h.after_lt hb)] with t ht
  exact (h.upper ht).trans_lt hb'

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.reaches (h : Regular p) (t : ℝ) :
    t ≤ (p (epoch t p)).2 := by
  have hd := (h.right (epoch t p)).snd_nhds
  refine ge_of_tendsto hd ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (h.after_lt hv).le

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.epoch_le (h : Regular p) :
    epoch t p ≤ u ↔ t ≤ (p u).2 := by
  constructor
  · intro he
    exact (h.reaches t).trans (h.strict.monotone he)
  exact fun ht => le_of_not_gt fun hu => ht.not_gt (h.before_lt hu)

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.epoch_zero (h : Regular p) :
    epoch t p = 0 ↔ t ≤ (p 0).2 := by
  rw [← h.epoch_le]
  exact le_bot_iff.symm

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.tip_zero (h : Regular p) (b : Bool) (ht : t ≤ (p 0).2) :
    tip b t p = p 0 := by
  rw [tip,h.epoch_zero.mpr ht]
  cases b
  · exact h.after _
  exact sample_zero _

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.last_le (h : Regular p) (ht : (p 0).2 ≤ t) :
    (tip true t p).2 ≤ t := by
  rcases eq_zero_or_pos (epoch t p) with he|he
  · rw [tip,he,sample_zero]
    exact ht
  have hv := ((h.before he).comp (from_left he)).snd_nhds
  refine le_of_tendsto hv ?_
  exact (from_left he).eventually self_mem_nhdsWithin |>.mono fun _ hu => (h.before_lt hu).le

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.hit (h : Regular p) (hst : s ≤ t) (he : t ≤ (p (epoch s p)).2) :
    epoch t p = epoch s p :=
  le_antisymm (h.epoch_le.mpr he) (h.mono hst)

#print axioms Regular.epoch_le

end NonLocalLib.Application.H5Path
