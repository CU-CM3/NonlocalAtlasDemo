module

public import NonLocalLib.Kernel.SliceIntegralTime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differentiating the impulse at an assigned time

The necessary and sufficient condition uses averages of the resultant
load, which are insensitive to individual time slices. Continuity at
the chosen time is one sufficient condition.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.SliceIntegral

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T t : ℝ}

variable {P F : ℝ → E}

def Average (F : ℝ → E) (t h : ℝ) := (h - t)⁻¹ • ∫ s in t..h, F s

theorem criterion (ht : t ∈ Icc 0 T) (hi : IntervalIntegrable F volume 0 T)
    (he : ∀ r ∈ Icc 0 T, P r = P 0 + ∫ s in (0:ℝ)..r, F s) :
    (HasDerivWithinAt P (F t) (Icc 0 T) t ↔
      Tendsto (Average F t) (𝓝[Icc 0 T \ {t}] t) (𝓝 (F t))) ∧
    (ContinuousWithinAt F (Icc 0 T) t → HasDerivWithinAt P (F t) (Icc 0 T) t) ∧
    (t ∈ Ioo 0 T → ContinuousAt F t → HasDerivAt P (F t) t) := by
  have h0 := ht.1.trans ht.2
  have hI : ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 T, IntervalIntegrable F volume r s := by
    intro r hr s hs
    apply hi.mono_set
    rw [uIcc_of_le h0]
    exact uIcc_subset_Icc hr hs
  have hi₀ := hI 0 (left_mem_Icc.mpr h0) t ht
  have hsuff : ContinuousWithinAt F (Icc 0 T) t → HasDerivWithinAt P (F t) (Icc 0 T) t := by
    intro hc
    have hm : StronglyMeasurableAtFilter F (𝓝[Icc 0 T] t) volume := by
      refine ⟨Icc 0 T, self_mem_nhdsWithin, ?_⟩
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le h0).mp hi).aestronglyMeasurable
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) hi₀ hm hc
    refine (hd.const_add (P 0)).congr_of_eventuallyEq ?_ (he t ht)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact he r hr
  refine ⟨?_,hsuff,fun h hc => (hsuff hc.continuousWithinAt).hasDerivAt
    (Icc_mem_nhds h.1 h.2)⟩
  have heq : slope P t =ᶠ[𝓝[Icc 0 T \ {t}] t] Average F t := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : r ∈ Icc 0 T := hr.1
    rw [slope_def_module,he r hr',he t ht,
      ← intervalIntegral.integral_add_adjacent_intervals hi₀ (hI t ht r hr'),Average]
    congr 1
    abel
  rw [hasDerivWithinAt_iff_tendsto_slope]
  exact tendsto_congr' heq

end NonLocalLib.Kernel.SliceIntegral
