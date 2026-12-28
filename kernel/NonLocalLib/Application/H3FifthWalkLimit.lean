module

public import NonLocalLib.Application.H3FifthStoppedLimit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Finite-dimensional convergence of the continuous-time random walk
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
variable [Fintype I] {z : I → ℝ}
    {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {N : G → ℝ → ℕ} {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b g : ℝ → ℝ}

-- claim: H3-t4-2@1
/-- Journal pp. 625 and 631–632. For independent waits and jumps,
(2.5), (2.9), (3.6), the Section 2 limit properties and spatial operator
regular variation yield joint weak convergence in (4.4) at all finite
lists of nonnegative times. The finite lists may have repetitions.
The path-space M1 assertion requires a separate tightness argument. -/
theorem walk_limit [Nonempty I] [CompleteSpace E] [SecondCountableTopology (E →L[ℝ] E)]
    [ProperSpace (E →L[ℝ] E)]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P) (h : Regular (integer B) K)
    (hf : Full Q (fun w => A w 1)) (hs : SpatialMarginals I P Q B Y A)
    (ha : ∀ w, IsCadlag (A w)) (ha' : ∀ t, Measurable (fun w => A w t))
    (hw : Forward I R L b (totals J) U) (hjm : ∀ n, Measurable (J n))
    (hji : ∀ n, R.map (J n) = R.map (J 0)) (hjp : ∀ n, ∀ᵐ ω ∂R, 0 ≤ J n ω)
    (hq : Tendsto q atTop atTop) (hk : Tendsto (fun c => b (q c)*c) atTop (𝓝 1))
    (hc : Kinetic.ClockLaw L U g β) (hz : ∀ i, 0 ≤ z i) :
    TendstoInDistribution (stopped B Y q (renewals J) z) atTop (changed A U z)
      (fun _ => P.prod R) (Q.prod L) := by
  have hl := (hw.renewal_limit hjm hji hjp hq hk hc hz).2
  exact stopped_limit hm hi hd h hs.one_time hf hs ha ha' hc.paths hc.coordinates
    (renewals_measurable hjm) hq hl

#print axioms walk_limit

end LimitWalk

end NonLocalLib.Application.H3Fifth
