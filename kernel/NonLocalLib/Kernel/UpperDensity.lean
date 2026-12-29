module
public import NonLocalLib.Kernel.ScreenBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise upper density control of a finite measure on the screen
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

variable {s t K M : ℝ} {f g : E → ℝ} {y z : E}

theorem closed_upper (hr : 0 < r) (x : E) :
    volume.real (closedBall x r) ≤
      ((2:ℝ)^finrank ℝ E * volume.real (ball (0:E) 1)) * r^finrank ℝ E := by
  have hs : closedBall x r ⊆ ball x (2*r) :=
    closedBall_subset_ball (by linarith)
  refine (measureReal_mono hs measure_ball_lt_top.ne).trans_eq ?_
  rw [ball_scaling x (by positivity : 0 < 2*r),mul_pow]
  ring

theorem upper_density (μ : Measure E) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂volume, ∃ K : ℝ, 0 ≤ K ∧ ∃ s : ℝ, 0 < s ∧ ∀ r, 0 < r → r ≤ s →
      μ.real (closedBall x r) ≤ K * r^finrank ℝ E := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ volume,μ.rnDeriv_lt_top volume]
    with x hx hf
  obtain ⟨k,hk,hk'⟩ := exists_between hf
  have hb := hx.eventually (gt_mem_nhds hk)
  obtain ⟨s,hs,ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  refine ⟨k.toReal * (2^finrank ℝ E * volume.real (ball (0:E) 1)),
    by positivity,s/2,half_pos hs,fun r hr hr' => ?_⟩
  have he : μ (closedBall x r) / volume (closedBall x r) < k := ht ⟨hr,by linarith⟩
  have hu := (ENNReal.div_le_iff (measure_closedBall_pos volume x hr).ne'
    measure_closedBall_lt_top.ne).mp he.le
  have hv := ENNReal.toReal_mono (ENNReal.mul_ne_top hk'.ne measure_closedBall_lt_top.ne) hu
  rw [ENNReal.toReal_mul] at hv
  rw [mul_assoc]
  exact hv.trans (mul_le_mul_of_nonneg_left (closed_upper hr x) (by positivity))

#print axioms closed_upper
#print axioms upper_density

end NonLocalLib.Kernel.Slicing
