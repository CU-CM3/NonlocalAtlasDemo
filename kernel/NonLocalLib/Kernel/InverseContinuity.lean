module

public import NonLocalLib.Kernel.InverseClock

/-!
# Continuous first passage

Jumps of a strictly increasing path flatten its inverse. Strict increase
rules out jumps in first passage, including at the initial level.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.InverseClock

open Set Filter Topology

/-- The inverse of a strictly rising, right-continuous unbounded clock is continuous. -/
theorem Path.inverse_continuous {S : ℝ → ℝ} (h : Path S) : Continuous (inverse S) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    by_cases h₀ : 0 ≤ a
    · have hl : S a < t := lt_of_not_ge fun hl =>
        ha.not_ge ((h.inverse_le_iff h₀).mpr hl)
      filter_upwards [lt_mem_nhds hl] with u hu
      exact lt_of_not_ge fun hn => hu.not_ge ((h.inverse_le_iff h₀).mp hn)
    · exact Eventually.of_forall fun u => (lt_of_not_ge h₀).trans_le (h.inverse_nonneg u)
  · intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    have hb' := (h.inverse_nonneg t).trans hb.le
    have hs : t < S b := lt_of_le_of_lt
      ((h.inverse_le_iff (h.inverse_nonneg t)).mp le_rfl)
      (h.rising (h.inverse_nonneg t) hb' hb)
    filter_upwards [gt_mem_nhds hs] with u hu
    exact lt_of_le_of_lt ((h.inverse_le_iff hb').mpr hu.le) hba

#print axioms Path.inverse_continuous

end NonLocalLib.Kernel.InverseClock
