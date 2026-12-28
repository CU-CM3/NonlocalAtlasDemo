module

public import NonLocalLib.Application.H3FifthIncrements

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The iterated short-increment limit
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Spatial
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {m n k : ℕ}
variable [CompleteSpace E] {V : W → E} {η : ℝ≥0∞}
variable [NormedSpace ℝ E] {B : ℕ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E}


def oscillation (P : Measure Ω) (B : ℕ → E ≃L[ℝ] E) (Y : ℕ → Ω → E)
    (T ε h : ℝ) (n : ℕ) :=
  ⨆ s ∈ Icc 0 T, ⨆ t ∈ Icc 0 T, ⨆ (_ : |s-t| ≤ h),
    P {ω | ε < ‖spatial B Y n t ω - spatial B Y n s ω‖}

-- claim: H3-t4-1@1
/-- Formula (4.1), journal p. 630. The supremum is over pairs of
observation times, outside the probability, and the right limit in h
is taken after the upper limit in the sample size. -/
theorem short_limit (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (h : Regular B K) (law : TendstoInDistribution (normalized B Y) atTop V (fun _ => P) Q)
    (he : 0 < ε) (T : ℝ) :
    Tendsto (fun r => limsup (oscillation P B Y T ε r) atTop) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact (not_lt_of_ge (show 0 ≤ a from bot_le) ha).elim
  intro η hη
  obtain ⟨u,hu,hu'⟩ := exists_between hη
  obtain ⟨δ,hδ,hh⟩ := short_increments hm hi hd h law he hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr
  apply lt_of_le_of_lt _ hu'
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [hh] with n hn
  exact iSup₂_le fun s hs => iSup₂_le fun t ht => iSup_le fun hst =>
    (hn s t hs.1 ht.1 (hst.trans hr.le)).le

#print axioms short_limit

end Spatial

end NonLocalLib.Application.H3Fifth
