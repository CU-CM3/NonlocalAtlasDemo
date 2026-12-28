module

public import NonLocalLib.Application.H3FifthSmallShifts
public import NonLocalLib.Application.H3FifthOscillation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The iterated oscillation limit under just the marginal convergence inputs
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Direct
open Spatial LimitWalk Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℕ → Ω → E} {A : W → ℝ → E} {V : W → E}
variable {η : ℝ≥0∞} {u : ℕ → ℝ}

-- claim: H3-t4-1@1
/-- Journal p. 630, equation (4.1). Starting with iid jumps and
the finite-dimensional convergence (2.9) to a coordinate-measurable
càdlàg process, derive the full iterated estimate by translating
blocks. No compact-uniform form of regular variation is needed. -/
theorem iterated [Fintype I] [Nonempty I]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hs : SpatialMarginals I P Q B Y A) (hc : ∀ w, IsCadlag (A w))
    (ha : ∀ t, Measurable (fun w => A w t))
    (he : 0 < ε) (T : ℝ) :
    Tendsto (fun r => limsup (oscillation P (integer B) Y T ε r) atTop) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact (not_lt_of_ge (show 0 ≤ a from bot_le) ha).elim
  intro η hη
  obtain ⟨u,hu,hu'⟩ := exists_between hη
  obtain ⟨δ,hδ,hh⟩ := short hm hi hd hs hc ha tendsto_natCast_atTop_atTop he hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr
  apply lt_of_le_of_lt _ hu'
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [hh] with n hn
  refine iSup₂_le fun s h₁ => iSup₂_le fun t h₂ => iSup_le fun hst => ?_
  have hh' := hn s t (hst.trans hr.le)
  simpa only [dist_eq_norm,scaled,max_eq_left h₁.1,max_eq_left h₂.1,
    spatial,cell,integer] using hh'.le

#print axioms iterated

end Direct

end NonLocalLib.Application.H3Fifth
