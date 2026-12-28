module

public import NonLocalLib.Application.H3FifthEndpointTails
public import NonLocalLib.Application.H3FifthShiftedBlocks

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Uniform short increments without a matrix regularity assumption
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

theorem ordered [Fintype I] [Nonempty I]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hs : SpatialMarginals I P Q B Y A) (hc : ∀ w, IsCadlag (A w))
    (ha : ∀ t, Measurable (fun w => A w t))
    (hu : Tendsto u atTop atTop) (he : 0 < ε) (hη : 0 < η) :
    ∃ d > 0, ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t-s ≤ d →
      P {ω | ε < dist (scaled B Y (u n) ω t) (scaled B Y (u n) ω s)} < η := by
  obtain ⟨d,hd',hh⟩ := good_pairs hs hc ha hu he hη
  refine ⟨d/2,half_pos hd',?_⟩
  filter_upwards [hh,hu.eventually (eventually_ge_atTop (2/d))] with n hn h₁
  intro s t hp hst ht
  have h₂ : 0 < u n := lt_of_lt_of_le (by positivity) h₁
  obtain ⟨x,hx,hx'⟩ := hn _ (block_size hd' h₁ hp hst ht)
  rw [blocks hm hi hd B h₂ hp hst]
  rw [shifted hm hi hd B h₂ hx.le] at hx'
  exact hx'

-- claim: H3-t4-1@1
/-- Journal p. 630, the estimate behind (4.1). This alternative
proof uses (2.9), right continuity at zero and the actual block laws.
Translating a small integer block to two good endpoints removes every
matrix regularity or decay hypothesis, even at moving real scales. -/
theorem short [Fintype I] [Nonempty I]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hs : SpatialMarginals I P Q B Y A) (hc : ∀ w, IsCadlag (A w))
    (ha : ∀ t, Measurable (fun w => A w t))
    (hu : Tendsto u atTop atTop) (he : 0 < ε) (hη : 0 < η) :
    ∃ d > 0, ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ, |s-t| ≤ d →
      P {ω | ε < dist (scaled B Y (u n) ω t) (scaled B Y (u n) ω s)} < η := by
  obtain ⟨d,hd',hh⟩ := ordered hm hi hd hs hc ha hu he hη
  refine ⟨d,hd',?_⟩
  filter_upwards [hh] with n hn
  intro s t hst
  have hx := abs_max_sub_max_le_max s 0 t 0
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg (s-t))] at hx
  have hy := hx.trans hst
  rcases le_total (max s 0) (max t 0) with h|h
  · have hz := hn _ _ (le_max_right _ _) h ((abs_sub_le_iff.mp hy).2)
    simpa only [scaled,max_assoc,max_self] using hz
  have hz := hn _ _ (le_max_right _ _) h ((abs_sub_le_iff.mp hy).1)
  simpa only [scaled,max_assoc,max_self,dist_comm] using hz

#print axioms short

end Direct

end NonLocalLib.Application.H3Fifth
