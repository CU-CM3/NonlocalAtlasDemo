module
public import NonLocalLib.Kernel.CapError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Countable tests for the one-sided approximate limit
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

variable {b : F} {m y z : E} {a t : ℝ}

theorem capBound.real_radius (hi : Integrable u volume) (h : capBound u x n c a t)
    (ha : 0 ≤ a) (hr : 0 < r) (hs : 2*r < t) :
    capError u x n c r ≤ a * 2^finrank ℝ E * r^finrank ℝ E := by
  obtain ⟨q,hq,hqr⟩ := exists_rat_btwn (show r < 2*r by linarith)
  have hm : capRegion x n r ⊆ capRegion x n q :=
    inter_subset_inter_left _ (ball_subset_ball hq.le)
  have hb : capError u x n c r ≤ capError u x n c q :=
    setIntegral_mono_set (cap_integrable hi x n c q) (Eventually.of_forall fun _ =>
      norm_nonneg _) (Eventually.of_forall hm)
  rw [mul_assoc,← mul_pow]
  exact (hb.trans (h q (hr.trans hq) (hqr.trans hs))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr.trans hq).le hqr.le _) ha)

theorem capTrace_iff_bounds (hi : Integrable u volume) :
    capTrace u x n c ↔ ∀ a : ℚ, (0:ℝ) < a →
      ∃ t : ℚ, (0:ℝ) < t ∧ capBound u x n c a t := by
  refine ⟨fun h _ ha => h.bounds ha,fun h => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hv := unit_ball_positive E
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn
    (show (0:ℝ) < ε * volume.real (ball (0:E) 1) / 2^finrank ℝ E by positivity)
  obtain ⟨t,ht,hb⟩ := h a ha
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
    (gt_mem_nhds (show (0:ℝ) < t/2 by positivity))] with r hr hl
  have hr' : 0 < r := hr
  have hl' : r < t/2 := hl
  change dist (capError u x n c r / volume.real (ball x r)) 0 < ε
  have h0 : 0 ≤ capError u x n c r := integral_nonneg (fun _ => norm_nonneg _)
  rw [Real.dist_eq,sub_zero,ball_scaling x hr',abs_of_nonneg (by positivity),
    div_lt_iff₀ (by positivity)]
  refine (hb.real_radius hi ha.le hr' (by linarith)).trans_lt ?_
  have hlt := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp ha')
    (pow_pos hr' (finrank ℝ E))
  exact hlt.trans_eq (by ring)

#print axioms capBound.real_radius
#print axioms capTrace_iff_bounds

end NonLocalLib.Kernel.Slicing
