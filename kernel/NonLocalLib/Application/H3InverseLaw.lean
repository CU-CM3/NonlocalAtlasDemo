module

public import NonLocalLib.Application.H3ClockPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Dependence for the inverse stable subordinator

Use (3.1) for the hitting time. A positive strictly stable clock has strictly increasing paths almost surely. Its inverse is continuous and cannot have independent increments.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Clock

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real
open NonLocalLib.Kernel InverseClock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β : ℝ}

namespace Law
variable (c : Law P U β)
include c

theorem atomless {t : ℝ} (ht : 0 < t) (a : ℝ) : ∀ᵐ ω ∂P, U ω t ≠ a := by
  have hp := Real.rpow_pos_of_pos ht (1/β)
  apply (c.at_time ht).symm.ae_snd (p := fun x => x ≠ a)
    (measurableSet_singleton a).compl
  have h := c.unit_atom (a/t^(1/β))
  rw [Measure.map_apply (c.eval _ zero_le_one) (measurableSet_singleton _)] at h
  apply ae_iff.mpr
  apply measure_mono_null _ h
  intro ω hω
  change U ω 1 = a/t^(1/β)
  exact (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans (not_not.mp hω))

-- claim: H3-t3-1@1
/-- Theorem 3.1, p. 628. There are adjacent intervals on which the
increments of the actual first-passage clock are dependent, for any
positive strictly stable subordinator of index strictly between zero
and one. The proof uses no absolute-continuity or moment premise. -/
theorem inverse_increments :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ ¬ IndepFun
      (fun ω => inverse (U ω) s - inverse (U ω) 0)
      (fun ω => inverse (U ω) t - inverse (U ω) s) P := by
  obtain ⟨V,hV,hVM,he⟩ := Dependence.modification c.valid c.eval
  have hl : ∀ a : ℝ, ¬ (∀ᵐ ω ∂P, V ω 1 = a) := by
    intro a hc
    obtain ⟨ω,hω,heq,hc'⟩ := ((c.atomless one_pos a).and (he.and hc)).exists
    exact hω (by rw [heq,hc'])
  obtain ⟨s,t,hs,ht,hdep⟩ := Dependence.dependence hV hVM hl
  refine ⟨s,t,hs,ht,fun hind => hdep (hind.congr ?_ ?_)⟩
  · filter_upwards [he] with ω hω
    simp only [hω,RandomTime.inverse_zero (hV ω),sub_zero]
  · filter_upwards [he] with ω hω
    rw [hω]

#print axioms atomless
#print axioms inverse_increments

end Law

end NonLocalLib.Application.H3.Clock
