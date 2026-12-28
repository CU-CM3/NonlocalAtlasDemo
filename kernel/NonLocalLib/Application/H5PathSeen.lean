module

public import NonLocalLib.Application.H5PathVisible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Visibility of observation time and post-passage state

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1709 and 1715–1717.
DOI 10.1214/13-AOP905.
Time cuts are stopped events by taking the minimum of two levels.
Sampling the post-passage coordinates by stopped paths then gives
both observables required for the conditional law.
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


omit [ProperSpace X] [BorelSpace X] in
theorem Usual.physical_time (hu : Usual F P) (ha : Adapted F)
    (hr : ∀ᵐ p ∂P, Regular p) (h : Optional F T) :
    Measurable[physical F T h] T := by
  apply measurable_of_Iic
  intro a
  change Known F T {p | T p ≤ a}
  intro t u
  have hd := h (min a t) u
  have hs := hu.epoch_stops ha hr t u
  apply hu.null _ _ _ (hd.inter hs)
  · exact ((measurableSet_le (h.ambient hu) measurable_const).inter
      (measurableSet_le (h.ambient hu) measurable_const)).inter (hu.ambient _ _ hs)
  filter_upwards [hr] with p hp
  simp only [mem_inter_iff,mem_ofPred_eq,mem_univ,true_and,le_min_iff]
  exact ⟨fun hx => ⟨hx.1.1,hx.2⟩,fun hx => ⟨⟨hx.1,(hp.mono (min_le_right _ _)).trans hx.2⟩,hx.2⟩⟩

theorem Usual.observed (hu : Usual F P) (ha : Adapted F)
    (hr : ∀ᵐ p ∂P, Regular p) (h : Optional F T) :
    Observed F T (physical F T h) := by
  have hm := run_meas (h.ambient hu)
  have hs := hu.stops hr (h.ambient hu) h
  refine ⟨fun _ hb => Known.ambient hb hu,hu.physical_time ha hr h,?_,fun _ hb => hb⟩
  intro D hd
  exact hu.physical_of_seen hr h ((sample_meas false).comp (hm.prodMk measurable_id) hd)
    (hu.sampled ha hr hs hm hd)

#print axioms Usual.observed

end NonLocalLib.Application.H5Path
