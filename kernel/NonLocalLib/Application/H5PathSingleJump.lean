module

public import NonLocalLib.Application.H5PathCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The unique jump selected by an observation

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1705–1706 and 1718–1719.
DOI 10.1214/13-AOP905.
At positive age the pre-jump clock is strictly below t. The post-jump
clock can equal t. The selected operational instant is exactly E(t).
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

def increment (u : ℝ≥0) (p : Path X) := p u - sample true u p

def selected (t : ℝ) (z q : X × ℝ) := z.2 < t ∧ t ≤ z.2 + q.2

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.left_between (h : Regular p) (hu : u < w) :
    (p u).2 ≤ (sample true w p).2 := by
  have hw := zero_le.trans_lt hu
  apply ge_of_tendsto ((h.before hw).comp (from_left hw)).snd_nhds
  filter_upwards [(tendsto_nhdsWithin_iff.mp (from_left hw)).1.eventually (Ioi_mem_nhds hu)]
    with n hn
  exact h.strict.monotone (le_of_lt hn)

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.beyond (h : Regular p) (_ht : (p 0).2 ≤ t)
    (he : (tip true t p).2 < t) : 0 < epoch t p := by
  by_contra! hh
  have h0 := le_antisymm hh zero_le
  rw [tip,h0,sample_zero] at he
  exact (h.epoch_zero.mp h0).not_gt he

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.selected_iff (h : Regular p) (u : ℝ≥0) :
    selected t (sample true u p) (increment u p) ↔
      u = epoch t p ∧ (tip true t p).2 < t := by
  have hd : (sample true u p).2 + (increment u p).2 = (p u).2 := by
    rw [increment,Prod.snd_sub]; linarith
  rw [selected,hd,← h.epoch_le]
  constructor
  · rintro ⟨ht,hu⟩
    have he : u = epoch t p := by
      refine le_antisymm (le_of_not_gt fun hx => ?_) hu
      exact ht.not_ge ((h.reaches t).trans (h.left_between hx))
    exact ⟨he,by rw [he] at ht; exact ht⟩
  rintro ⟨he,ht⟩
  rw [he]
  exact ⟨ht,le_rfl⟩

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.earlier (h : Regular p) (hs : s < (tip true t p).2)
    (hu : 0 < epoch t p) : epoch s p < epoch t p := by
  have hl := ((h.before hu).comp (from_left hu)).snd_nhds
  have he := hl.eventually (Ioi_mem_nhds hs)
  obtain ⟨n,hn,hn'⟩ := (he.and ((from_left hu).eventually self_mem_nhdsWithin)).exists
  exact (h.upper hn).trans_lt hn'

#print axioms Regular.selected_iff

end NonLocalLib.Application.H5Path
