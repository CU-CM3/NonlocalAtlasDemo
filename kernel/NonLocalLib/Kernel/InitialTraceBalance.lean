module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The initial trace of a balance law

Pointwise differentiation away from zero and integrability of the
total rate determine an unambiguous right trace. The datum assigned at
zero satisfies the global balance precisely when it equals this trace.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.InitialTrace

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {energy rate : ℝ → E}

theorem increments (ht : 0 < T) (hi : IntervalIntegrable rate volume 0 T)
    (hd : ∀ s ∈ Ioc 0 T, HasDerivAt energy (rate s) s) {a : ℝ} (ha : a ∈ Ioc 0 T) :
    (∫ s in a..T, rate s) = energy T - energy a := by
  have hI : uIcc a T ⊆ uIcc 0 T := by
    rw [uIcc_of_le ha.2, uIcc_of_le ht.le]
    exact Icc_subset_Icc_left ha.1.le
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hi.mono_set hI)
  rw [uIcc_of_le ha.2]
  exact fun s hs => hd s ⟨ha.1.trans_le hs.1,hs.2⟩

theorem trace_balance (ht : 0 < T) (hi : IntervalIntegrable rate volume 0 T)
    (hd : ∀ s ∈ Ioc 0 T, HasDerivAt energy (rate s) s) :
    Tendsto energy (𝓝[>] (0:ℝ)) (𝓝 (energy T - ∫ s in (0:ℝ)..T, rate s)) ∧
    ((∫ s in (0:ℝ)..T, rate s) = energy T - energy 0 ↔
      Tendsto energy (𝓝[>] (0:ℝ)) (𝓝 (energy 0))) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le ht.le] at hc
  have hlim : Tendsto (fun a => ∫ s in (0:ℝ)..a, rate s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (hc 0 (left_mem_Icc.mpr ht.le)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (mem_of_superset (Ioc_mem_nhdsGT ht) Ioc_subset_Icc_self)) : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 T] 0)
    simpa using h
  let c := energy T - ∫ s in (0:ℝ)..T, rate s
  have hl : Tendsto energy (𝓝[>] (0:ℝ)) (𝓝 c) := by
    have h := hlim.const_add c
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT ht] with a ha
    have h₁ : uIcc 0 a ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.le,uIcc_of_le ha.1.le]
      exact Icc_subset_Icc_right ha.2
    have h₂ : uIcc a T ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.le,uIcc_of_le ha.2]
      exact Icc_subset_Icc_left ha.1.le
    dsimp [c]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set h₁) (hi.mono_set h₂),
      increments ht hi hd ha]
    abel
  refine ⟨hl,?_,fun h => ?_⟩
  · intro h
    simpa [c,h] using hl
  · have he := tendsto_nhds_unique hl h
    rw [← he]
    simp [c]

end NonLocalLib.Kernel.InitialTrace
