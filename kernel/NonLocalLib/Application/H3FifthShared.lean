module

public import NonLocalLib.Application.H3FifthPlateau

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · No simultaneous jumps on the independent product law
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open NonLocalLib.Kernel.InverseClock Function
namespace Change
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → ℝ → E} {U : W → ℝ → ℝ}


omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem Compatible.continuous_clock {a : ℝ → E} {D : ℝ → ℝ}
    (h : Compatible a D) (hp : Path D) (hx : 0 < x)
    (hj : leftLim a x ≠ a x) : ContinuousAt D x := by
  have h₀ (y : ℝ) (hy : 0 ≤ y) : 0 ≤ D y := by
    rw [← hp.start]
    exact hp.rising.monotoneOn le_rfl hy hy
  have hi : inverse D (D x) = x := by
    apply ((hp.inverse_le_iff hx.le).mpr le_rfl).antisymm
    by_contra! he
    have hl := hp.inverse_nonneg (D x)
    exact (hp.rising hl hx.le he).not_ge ((hp.inverse_le_iff hl).mp le_rfl)
  apply continuousAt_iff_continuous_left_right.mpr
  refine ⟨continuousWithinAt_Iio_iff_Iic.mp ?_,hp.right x hx.le⟩
  apply tendsto_order.mpr
  constructor
  · intro s hs
    by_cases hn : 0 ≤ s
    · have he : inverse D s < x := by
        apply lt_of_le_of_ne ((hp.inverse_le_iff hx.le).mpr hs.le)
        intro he
        have hh := h s _ hn hs (he.trans hi.symm)
        rw [hi] at hh
        exact hj hh
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds he)] with y hy
      have hv := hp.inverse_nonneg s
      exact ((hp.inverse_le_iff hv).mp le_rfl).trans_lt (hp.rising hv (hv.trans hy.le) hy)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)] with y hy
    exact (not_le.mp hn).trans_le (h₀ _ hy.le)
  intro s hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx),self_mem_nhdsWithin] with y hy hy'
  exact (hp.rising hy.le hx.le hy').trans hs

-- claim: H3-t4-2@1
/-- Journal p. 632. The spatial Lévy path and the increasing subordinator
cannot jump at the same positive operational time on this independent law.
In fact the subordinator is continuous at every spatial jump almost surely. -/
theorem no_shared_jump (ha : ∀ ω, IsCadlag (A ω)) (hm : ∀ t, Measurable (fun ω => A ω t))
    (h₀ : ∀ᵐ ω ∂P, A ω 0 = 0) (hs : Stationary P A)
    (hp : ∀ w, Path (U w)) (hu : ∀ t ≥ 0, Measurable (fun w => U w t)) :
    ∀ᵐ p ∂P.prod Q, ∀ x > 0, leftLim (A p.1) x ≠ A p.1 x → ContinuousAt (U p.2) x := by
  filter_upwards [compatible (Q := Q) ha hm h₀ hs hp hu] with p h
  exact fun _ hx hj => h.continuous_clock (hp _) hx hj

#print axioms no_shared_jump

end Change

end NonLocalLib.Application.H3Fifth
