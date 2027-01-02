module

public import NonLocalLib.Kernel.GaussianInfiniteMoment
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A zero logarithmic coefficient without a power expansion

Write L = −log |ξ|. The modes with level at most L use the
quadratic estimate. For higher levels the exponentially small mass
replaces that estimate. Together they give a summable majorant.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.GaussianPacket

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Real Module
open scoped FourierTransform

def depth (x : ℝ) := -log |x|
def ratio (x : ℝ) (n : ℕ) := drop n rate x / (x ^ 2 * depth x)

theorem depth_limit : Tendsto depth (𝓝[≠] 0) atTop := by
  have he : depth = fun x => -log x := by funext x; rw [depth,log_abs]
  rw [he]
  exact tendsto_neg_atBot_atTop.comp tendsto_log_nhdsNE_zero

theorem weight_vs_depth (n : ℕ) {x : ℝ} (hx : x ≠ 0) (hl : 1 ≤ depth x)
    (hq : depth x ≤ level n) :
    weight n * level n ≤ x ^ 2 * depth x := by
  have hm : level n ≤ exp (2 * (level n - depth x)) * depth x := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (2 * (level n - depth x)))
      (show 0 ≤ depth x by linarith)
    nlinarith only [hh,hq,mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hl)]
  refine (mul_le_mul_of_nonneg_left hm (weight_pos n).le).trans_eq ?_
  rw [← mul_assoc,weight,← exp_add,show -(2 * level n) + 2 * (level n - depth x) =
    log |x| + log |x| by unfold depth;ring,exp_add,exp_log (abs_pos.mpr hx),← sq,sq_abs]

theorem ratio_bound {x : ℝ} (hx : x ≠ 0) (hl : 1 ≤ depth x) (n : ℕ) :
    ‖ratio x n‖ ≤ (rate + 1) * (1 / level n) := by
  have hp : 0 < depth x := zero_lt_one.trans_le hl
  have hc := rate_pos
  have hn := level_pos n
  have hs := drop_pos hc x n
  rw [ratio,Real.norm_of_nonneg (by positivity),← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) hn]
  rcases le_total (level n) (depth x) with h|h
  · have he := mul_le_mul (drop_bound n rate x) h hn.le (by positivity)
    nlinarith only [he,mul_nonneg (sq_nonneg x) hp.le]
  have he := (mul_le_mul_of_nonneg_right (drop_le n rate x) hn.le).trans (weight_vs_depth n hx hl h)
  exact he.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hc]))

theorem term_limit (n : ℕ) : Tendsto (fun x => ratio x n) (𝓝[≠] 0) (𝓝 0) := by
  have hc := rate_pos
  have ht : Tendsto (fun x => rate / depth x) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop depth_limit
  apply squeeze_zero' _ _ ht
  · filter_upwards [depth_limit.eventually (eventually_gt_atTop 0)] with x hx
    exact div_nonneg (drop_pos hc x n) (mul_nonneg (sq_nonneg x) hx.le)
  filter_upwards [self_mem_nhdsWithin,depth_limit.eventually (eventually_gt_atTop 0)] with x hx hl
  have hp : x ≠ 0 := hx
  rw [ratio,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (sq_pos_of_ne_zero hp)).mpr
    (drop_bound n rate x)) hl.le

theorem zero_log :
    Tendsto (fun x : ℝ => angularDrop x / (x ^ 2 * (-log |x|))) (𝓝[≠] 0) (𝓝 0) := by
  have hh : ∀ᶠ x in 𝓝[≠] (0:ℝ), ∀ n, ‖ratio x n‖ ≤ (rate+1)*(1/level n) := by
    filter_upwards [self_mem_nhdsWithin,depth_limit.eventually (eventually_ge_atTop 1)]
      with x hx hl
    exact ratio_bound hx hl
  have ht := tendsto_tsum_of_dominated_convergence (f:=ratio) (g:=fun _ => 0)
    (majorant.mul_left (rate + 1)) term_limit hh
  simp only [tsum_zero] at ht
  have hm := ht.const_mul (mass⁻¹)
  rw [mul_zero] at hm
  refine hm.congr fun x => ?_
  simp only [ratio,tsum_div_const,loss_eq,depth,mul_div_assoc]

end NonLocalLib.Kernel.GaussianPacket
