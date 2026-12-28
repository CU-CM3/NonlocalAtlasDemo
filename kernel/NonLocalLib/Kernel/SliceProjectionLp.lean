module

public import NonLocalLib.Kernel.SliceProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Passage of the ambient L² limit and uniform bounds to the sections -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}
variable {e : ι → Body d} {r : ι → ℝ} {U : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w v₀ : Body d → V} {z : ℕ → Body d → V}

variable (P : Projection ι V)

theorem Projection.limit_mem [IsFiniteMeasure μ] (he : Measurable e)
    (h : ∀ i, ‖e i‖ = 1) (hU : IsOpen U) (hw : Measurable w)
    (hm : MemLp w 2 (volume.restrict U)) :
    ∀ᵐ p ∂lineMeasure μ e, MemLp (P.sectionAt e w p) 2 (volume.restrict (windowSet U e p)) := by
  have heq : quadratic (volume.restrict U) w = eLpNorm w 2 (volume.restrict U) ^ (2:ℝ) := by
    rw [quadratic_root hm.aestronglyMeasurable,← ENNReal.rpow_mul]
    norm_num
  have ht : μ univ * quadratic (volume.restrict U) w < ∞ := by
    rw [heq]
    exact ENNReal.mul_lt_top (measure_lt_top _ _)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hm.eLpNorm_ne_top)
  have h₀ := P.error_le (μ := μ) he h hU hw (measurable_const (a := (0:V)))
  change _ ≤ μ univ * quadratic _ (w-0) at h₀
  rw [sub_zero] at h₀
  have hf := ae_lt_top (SliceLimit.section_meas he hU (P.mismatch_meas hw measurable_const))
    (h₀.trans_lt ht).ne
  filter_upwards [hf] with p hp
  have hh : quadratic (volume.restrict (windowSet U e p)) (P.sectionAt e w p) < ∞ := by
    simpa only [sectionSum,mismatch,P.zero,sub_zero,quadratic,sectionAt] using hp
  have hi := (P.section_meas e hw p).aestronglyMeasurable (μ := volume.restrict (windowSet U e p))
  refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2:ℝ≥0∞) ≠ 0)).mpr ?_
  rw [quadratic_root hi]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hh.ne

theorem Projection.limit_error [IsFiniteMeasure μ] (he : Measurable e)
    (h : ∀ i, ‖e i‖ = 1) (hU : IsOpen U) (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hm : ∀ n, AEStronglyMeasurable (z n - w) (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ p, sliceError (windowSet U e) (P.sequenceAt e z)
      (P.sectionAt e w) n p ∂lineMeasure μ e) atTop (𝓝 0) := by
  have ht := (ENNReal.tendsto_mul (a := μ univ) (b := 0)
    (.inr (by simp)) (.inr (measure_ne_top _ _))).comp
      (tendsto_const_nhds.prodMk_nhds (quadratic_from_norm hm hv))
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => P.error_le he h hU (hz n) hw)

#print axioms Projection.limit_mem
#print axioms Projection.limit_error
end NonLocalLib.Kernel.SliceLimit
