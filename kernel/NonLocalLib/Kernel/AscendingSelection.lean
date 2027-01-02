module

public import NonLocalLib.Kernel.BochnerPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import NonLocalLib.Kernel.AscendingPath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reaching the initial trace along a full measure set
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Ascending

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u v : ℝ → H} {T a b h : ℝ}

theorem select {P : ℝ → Prop} (hP : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → P t)
    (ha : 0 < a) (hb : a ≤ T) : ∃ s ∈ Ioo 0 a, P s := by
  have hm : volume (Ioo (0:ℝ) a) ≠ 0 := by rw [Real.volume_Ioo,sub_zero]; positivity
  have _ := ae_restrict_neBot.mpr hm
  have he : ∀ᵐ t ∂volume.restrict (Ioo 0 a), t ∈ Ioo 0 a ∧ P t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hP] with t ht he
    exact ⟨ht,he ⟨ht.1,ht.2.trans_le hb⟩⟩
  exact he.exists

omit [CompleteSpace H] in
theorem Path.approach (hu : Path T u v) (ht : 0 < T) {τ : ℕ → ℝ}
    (hs : ∀ i, τ i ∈ Ioo 0 T) (he : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun i => u (τ i)) atTop (𝓝 (u 0)) := by
  have hc : AbsolutelyContinuousOnInterval u 0 T := by
    simpa using hu.translate ht.le (h := 0) (by simp) (by simp)
  exact (hc.continuousOn 0 left_mem_uIcc).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨he,.of_forall fun i => Icc_subset_uIcc (Ioo_subset_Icc_self (hs i))⟩)

end NonLocalLib.Kernel.Ascending
