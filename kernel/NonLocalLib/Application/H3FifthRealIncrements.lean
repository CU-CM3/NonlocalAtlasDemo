module

public import NonLocalLib.Application.H3FifthScaledClock

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Uniform short-increment estimates at real normalizations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Function
namespace LimitWalk
open Spatial Renewal Payoff
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {Y : ℕ → Ω → E} {K : ℝ → E →L[ℝ] E}
    {V : W → E} {A : W → ℝ → E} {η : ℝ≥0∞} {q : ℝ → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] in
theorem adjustment_probability {C : ℝ} (hc : 0 < C) (hr : 1 ≤ r)
    (hb : ‖adjustment B r‖ ≤ C) (s t : ℝ) :
    P {ω | ε < dist (scaled B Y r ω s) (scaled B Y r ω t)} ≤
    P {ω | ε/C <
      ‖spatial (integer B) Y ⌊r⌋₊ (ratioTime r s) ω -
        spatial (integer B) Y ⌊r⌋₊ (ratioTime r t) ω‖} := by
  apply measure_mono
  intro ω hω
  change ε < dist (scaled B Y r ω s) (scaled B Y r ω t) at hω
  rw [dist_eq_norm,adjust_scaled hr,adjust_scaled hr,← map_sub] at hω
  apply (div_lt_iff₀' hc).mpr
  exact hω.trans_le (((adjustment B r).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))

-- claim: H3-t4-2@1
/-- Journal pp. 630–632. Pass the short-increment bound to B(r)
and the real scale r appearing at the random observation times in
(4.4). Here (2.9) at one time controls the normalization ratio. -/
theorem real_short [CompleteSpace E] [SecondCountableTopology (E →L[ℝ] E)]
    [ProperSpace (E →L[ℝ] E)]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (h : Regular (integer B) K)
    (law : TendstoInDistribution (atOne B Y) atTop V (fun _ => P) Q)
    (hf : Full Q V) (he : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ r in atTop, ∀ s t : ℝ, |s-t| < δ →
      P {ω | ε < dist (scaled B Y r ω s) (scaled B Y r ω t)} < η := by
  obtain ⟨C,hc,hC⟩ := bounded_adjustment law hf
  obtain ⟨δ,hδ,hh⟩ := short_increments hm hi hd h (integer_law law) (div_pos he hc) hη
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hC,tendsto_nat_floor_atTop.eventually hh]
    with r hr hb hn
  intro s t hst
  apply (adjustment_probability hc hr hb s t).trans_lt
  apply hn _ _ (ratio_nonnegative hr _) (ratio_nonnegative hr _)
  rw [abs_sub_comm]
  exact (ratio_distance hr s t).trans (by linarith)

#print axioms real_short

end LimitWalk

end NonLocalLib.Application.H3Fifth
