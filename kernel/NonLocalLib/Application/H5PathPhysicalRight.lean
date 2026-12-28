module

public import NonLocalLib.Application.H5PathCompleteUsual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Usual conditions at the inverse clock

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
Strict increase of the original clock supplies a rational physical time between the current threshold and the next operational reading. Taking a countable union and using right continuity gives the physical right limit.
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

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.sees_mono (hu : Usual F P) (ha : Adapted F) (hr : ∀ᵐ p ∂P, Regular p)
    (hst : s ≤ t) (hB : Sees (completedFlow P F) (epoch s) B) :
    Sees (completedFlow P F) (epoch t) B := by
  intro u
  have he : MeasurableSet[completedFlow P F u] {p | epoch t p ≤ u} :=
    completed_self (hu.epoch_stops ha hr t u)
  apply completed_change ((hB u).inter he)
  filter_upwards [hr] with p hp
  simp only [mem_inter_iff,mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(hp.mono hst).trans h.2⟩,h.2⟩⟩

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.sees_right (hu : Usual F P) (ha : Adapted F) (hr : ∀ᵐ p ∂P, Regular p)
    (hB : ∀ s, t < s → Sees (completedFlow P F) (epoch s) B) :
    Sees (completedFlow P F) (epoch t) B := by
  intro u
  apply hu.full_right
  intro w hw
  have he : MeasurableSet[completedFlow P F w] {p | epoch t p ≤ u} :=
    completed_self (hu.increasing hw.le _ (hu.epoch_stops ha hr t u))
  have hm : MeasurableSet[completedFlow P F w]
      (⋃ s : {s : ℚ // t < (s:ℝ)}, B ∩ {p | epoch (s.val:ℝ) p ≤ w}) :=
    MeasurableSet.iUnion fun s => hB _ s.property w
  apply completed_change (hm.inter he)
  filter_upwards [hr] with p hp
  simp only [mem_inter_iff,mem_iUnion,mem_ofPred_eq,hp.epoch_le]
  constructor
  · rintro ⟨⟨_,h₁,_⟩,h₂⟩
    exact ⟨h₁,h₂⟩
  rintro ⟨hb,ht⟩
  obtain ⟨a,hl,hr'⟩ := exists_rat_btwn (ht.trans_lt (hp.strict hw))
  exact ⟨⟨⟨a,hl⟩,hb,hr'.le⟩,ht⟩

omit [ProperSpace X] [BorelSpace X] in
theorem sees_null (F : Flow X) (hb : P B = 0) (t : ℝ) :
    Sees (completedFlow P F) (epoch t) B :=
  fun u => completed_null F (measure_mono_null inter_subset_left hb) u

#print axioms Usual.sees_right

end NonLocalLib.Application.H5Path
