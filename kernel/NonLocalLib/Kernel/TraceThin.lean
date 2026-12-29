module
public import NonLocalLib.Kernel.NonthinTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative transfer from one-sided mean traces to zero half-ball density
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}
variable {L K σ δ : ℝ} {P : Set E}
variable {F : Type*} [NormedAddCommGroup F] {u : E → F} {c : F}

def capTrace (u : E → F) (x n : E) (c : F) : Prop :=
  Tendsto (fun r => (∫ y in capRegion x n r, ‖u y - c‖) / volume.real (ball x r))
    (𝓝[>] (0:ℝ)) (𝓝 0)

omit [FiniteDimensional ℝ E] in
theorem measurable_cap (x n : E) (r : ℝ) : MeasurableSet (capRegion x n r) :=
  measurableSet_ball.inter (measurableSet_lt measurable_const
    (show Continuous (fun y => ⟪n,y-x⟫) by fun_prop).measurable)

theorem capTrace.thin (h : capTrace u x n c) (ho : IsOpen D)
    (hx : x ∈ D) (hi : IntegrableOn u D)
    (hδ : 0 < δ) (hp : ∀ y ∈ P, δ ≤ ‖u y - c‖) : thinCap P x n := by
  intro a ha
  have hv := unit_ball_positive E
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have hg := h.eventually (gt_mem_nhds (div_pos (mul_pos hδ ha) hv))
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hε),hg] with r hr hs hl
  have hr' : 0 < r := hr
  have hm : capRegion x n r ⊆ D := inter_subset_left.trans
    ((ball_subset_ball (le_of_lt hs)).trans hb)
  have hf : volume (capRegion x n r) < ∞ := (measure_mono
    (show capRegion x n r ⊆ ball x r from inter_subset_left)).trans_lt measure_ball_lt_top
  let : IsFiniteMeasure (volume.restrict (capRegion x n r)) := isFiniteMeasure_restrict.mpr hf.ne
  have hu : IntegrableOn (fun y => ‖u y - c‖) (capRegion x n r) :=
    ((hi.mono_set hm).sub (integrableOn_const hf.ne)).norm
  have hg := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun y => norm_nonneg (u y-c))) hu δ
  have hz : volume.real (capRegion x n r ∩ P) ≤
      (volume.restrict (capRegion x n r)).real {y | δ ≤ ‖u y - c‖} := by
    have he : volume.real (capRegion x n r ∩ P) = (volume.restrict (capRegion x n r)).real P := by
      rw [measureReal_def,measureReal_def,Measure.restrict_apply' (measurable_cap x n r),inter_comm]
    rw [he]
    exact measureReal_mono hp
  have hh := (mul_le_mul_of_nonneg_left hz hδ.le).trans hg
  rw [ball_scaling x hr'] at hl
  have ht := (div_lt_iff₀ (mul_pos (pow_pos hr' _) hv)).mp hl
  apply (mul_lt_mul_iff_right₀ hδ).mp
  apply (hh.trans_lt ht).trans_eq
  field_simp

#print axioms measurable_cap
#print axioms capTrace.thin

end NonLocalLib.Kernel.Slicing
