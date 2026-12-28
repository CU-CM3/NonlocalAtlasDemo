module

public import NonLocalLib.Application.H3FifthPaths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dependent inverse-clock increments

Meerschaert and Scheffler, J. Appl. Probab. 41 (2004), pp. 625–628.
Only the rising unbounded càdlàg paths and the absolute continuity of
each positive-length stable increment are used. A two-interval
obstruction already rules out independent increments.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Dependence
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open NonLocalLib.Kernel InverseClock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {U : Ω → ℝ → ℝ}

omit [IsProbabilityMeasure P] in
theorem no_atom {Y : Ω → ℝ} (hy : Measurable Y)
    (ha : P.map Y ≪ (volume : Measure ℝ)) (a : ℝ) : ∀ᵐ ω ∂P, Y ω ≠ a := by
  have hz := ha (show (volume : Measure ℝ) {a} = 0 from measure_singleton _)
  rw [Measure.map_apply hy (measurableSet_singleton a)] at hz
  simpa [ae_iff,Set.preimage] using hz

-- claim: H3-t3-1@1
/-- There are two consecutive nonempty intervals with dependent inverse-clock
increments. Start at zero, observe at a positive time, then observe later.
The hypotheses hold for the stable clock on pp. 624–625. -/
theorem inverse_dependent (hm : ∀ t ≥ 0, Measurable (fun ω => U ω t))
    (hp : ∀ᵐ ω ∂P, U ω 0 = 0 ∧ MonotoneOn (U ω) (Ici 0) ∧
      (∀ t ≥ 0, ContinuousWithinAt (U ω) (Ici t) t) ∧
      (∀ a, ∃ t > 0, a < U ω t))
    (ha : ∀ s t : ℝ, 0 ≤ s → s < t →
      P.map (fun ω => U ω t - U ω s) ≪ (volume : Measure ℝ)) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ ¬ IndepFun
      (fun ω => inverse (U ω) s - inverse (U ω) 0)
      (fun ω => inverse (U ω) t - inverse (U ω) s) P := by
  have hn (s t : ℝ) (hs : 0 ≤ s) (h : s < t) (a : ℝ) :
      ∀ᵐ ω ∂P, U ω t - U ω s ≠ a :=
    no_atom ((hm t (hs.trans h.le)).sub (hm s hs)) (ha s t hs h) a
  have hv : ∀ᵐ ω ∂P, Path (U ω) := by
    refine valid_paths hp ?_
    intro s t hs h
    filter_upwards [hp,hn s t hs h 0] with ω hω h₀
    exact lt_of_le_of_ne (hω.2.1 hs (hs.trans h.le) h.le)
      (fun he => h₀ (sub_eq_zero.mpr he.symm))
  obtain ⟨V,hV,hVM,he⟩ := modification hv hm
  have hl : ∀ a : ℝ, ¬ (∀ᵐ ω ∂P, V ω 1 = a) := by
    intro a hc
    obtain ⟨ω,hω,h₀,heq,hc'⟩ := ((hn 0 1 le_rfl zero_lt_one a).and
      (hp.and (he.and hc))).exists
    exact hω (by rw [h₀.1,sub_zero,heq,hc'])
  obtain ⟨s,t,hs,ht,hdep⟩ := dependence hV hVM hl
  refine ⟨s,t,hs,ht,fun hind => hdep (hind.congr ?_ ?_)⟩
  · filter_upwards [he] with ω hω
    simp only [hω,RandomTime.inverse_zero (hV ω),sub_zero]
  · filter_upwards [he] with ω hω
    simp only [hω]

#print axioms inverse_dependent

end NonLocalLib.Application.H3.Dependence
