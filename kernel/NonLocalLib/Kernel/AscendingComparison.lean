module

public import NonLocalLib.Kernel.BochnerPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import NonLocalLib.Kernel.AscendingGrowth
public import NonLocalLib.Kernel.AscendingPath
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Comparison of translated solutions and right difference quotients
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Ascending

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u v : ℝ → H} {T a b h : ℝ}

variable {S : Set ℝ}

theorem Path.increment (hu : Path T u v) (hs : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → t ∈ S)
    (ho : Ordered S u v) (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hb : b+h < T) :
    ‖u (a+h)-u a‖ ≤ ‖u (b+h)-u b‖ := by
  have hc : AbsolutelyContinuousOnInterval u a b := by
    simpa using hu.translate hab (h := 0) (by linarith) (by linarith)
  have hq := hu.translate hab (h := h) (by linarith) hb.le
  apply expand (u := fun t => u (t+h)-u t) (v := fun t => v (t+h)-v t) hab (hq.sub hc)
  have hp := (measurePreserving_add_right volume h).quasiMeasurePreserving
  filter_upwards [hu.derivative,hp.ae hu.derivative,hs,hp.ae hs] with t dt dt' ht ht' hm
  have h1 : t ∈ Ioo 0 T := ⟨ha.trans_le hm.1,by linarith [hm.2]⟩
  have h2 : t+h ∈ Ioo 0 T := ⟨by linarith [hm.1],by linarith [hm.2]⟩
  exact ⟨(HasDerivAt.comp_add_const t h (dt' h2)).sub (dt h1),ho _ (ht' h2) _ (ht h1)⟩

theorem Path.nondecreasing (hu : Path T u v) (hs : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → t ∈ S)
    (ho : Ordered S u v) (ha : 0 < a) (hab : a ≤ b) (hb : b < T)
    (hda : HasDerivAt u (v a) a) (hdb : HasDerivAt u (v b) b) :
    ‖v a‖ ≤ ‖v b‖ := by
  apply le_of_tendsto_of_tendsto hda.tendsto_slope_zero_right.norm
    hdb.tendsto_slope_zero_right.norm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr hb))] with h hh ht
  have hp : 0 < h := hh
  have hq : h < T-b := ht
  rw [norm_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (hu.increment hs ho ha hab hp (by linarith)) (norm_nonneg _)

end NonLocalLib.Kernel.Ascending
