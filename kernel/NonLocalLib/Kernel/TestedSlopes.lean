module

public import NonLocalLib.Kernel.TrajectoryWeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limits of velocities on a closed time interval

Control second derivatives only after pairing with a fixed test. The estimate is
one-sided at the endpoints. There is no interchange of a liminf and integration.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Trajectory
open Filter Set Topology

variable {T t s K : ℝ} {x v a : ℝ → ℝ}

theorem testedSlope (hk : 0 ≤ K)
    (vel : ∀ r ∈ Icc 0 T, HasDerivWithinAt x (v r) (Icc 0 T) r)
    (acc : ∀ r ∈ Icc 0 T, HasDerivWithinAt v (a r) (Icc 0 T) r)
    (bd : ∀ r ∈ Icc 0 T, ‖a r‖ ≤ K)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (ne : s ≠ t) :
    ‖slope x t s - v t‖ ≤ K * ‖s-t‖ := by
  have sub := uIcc_subset_Icc ht hs
  have diff (r : ℝ) (hr : r ∈ uIcc t s) :
      HasDerivWithinAt (fun w => x w - w*v t) (v r - v t) (uIcc t s) r := by
    have e : HasDerivWithinAt (fun w => w*v t) (v t) (Icc 0 T) r := by
      simpa using ((hasDerivAt_id' r).mul_const (v t)).hasDerivWithinAt (s := Icc 0 T)
    exact ((vel r (sub hr)).sub e).mono sub
  have M (r : ℝ) (hr : r ∈ uIcc t s) : ‖v r - v t‖ ≤ K * ‖s-t‖ := by
    apply le_trans ((convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      acc bd ht (sub hr))
    apply mul_le_mul_of_nonneg_left _ hk
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    rcases mem_uIcc.mp hr with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
      linarith [h.2]
    · rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
      linarith [h.1]
  have e := (convex_Icc (min t s) (max t s)).norm_image_sub_le_of_norm_hasDerivWithin_le
    diff M left_mem_uIcc right_mem_uIcc
  rw [slope_def_field,div_sub' (sub_ne_zero.mpr ne),norm_div]
  rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ne))]
  rw [show x s - x t - (s - t)*v t = x s - s*v t - (x t - t*v t) by ring]
  exact e

theorem slopeLimit {f g h : ℕ → ℝ → ℝ} (hk : 0 ≤ K)
    (vel : ∀ n, ∀ r ∈ Icc 0 T, HasDerivWithinAt (f n) (g n r) (Icc 0 T) r)
    (acc : ∀ n, ∀ r ∈ Icc 0 T, HasDerivWithinAt (g n) (h n r) (Icc 0 T) r)
    (bd : ∀ n, ∀ r ∈ Icc 0 T, ‖h n r‖ ≤ K)
    (hx : ∀ r ∈ Icc 0 T, Tendsto (fun n => f n r) atTop (𝓝 (x r)))
    (ht : t ∈ Icc 0 T) {w : ℝ} (hw : Tendsto (fun n => g n t) atTop (𝓝 w)) :
    HasDerivWithinAt x w (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have b : Tendsto (fun s => K * ‖s-t‖) (𝓝[Icc 0 T \ {t}] t) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Icc 0 T \ {t}) (a := t))).sub
      (tendsto_const_nhds (x := t))).norm.const_mul K)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ b
  filter_upwards [self_mem_nhdsWithin] with s hs
  have ne : s ≠ t := hs.2
  have hl : Tendsto (fun n => slope (f n) t s) atTop (𝓝 (slope x t s)) := by
    simp_rw [slope_def_field]
    exact ((hx s hs.1).sub (hx t ht)).div_const _
  exact le_of_tendsto ((hl.sub hw).norm) (Eventually.of_forall fun n =>
    testedSlope hk (vel n) (acc n) (bd n) ht hs.1 ne)

#print axioms testedSlope
#print axioms slopeLimit
end NonLocalLib.Kernel.Trajectory
