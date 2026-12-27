module

public import NonLocalLib.Application.I6GradedDerivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy on the cell touching the singular boundary

The trial function is constant on the bottom cell. Integrating the flux avoids any pointwise bound on the derivative at zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}


def segment (a b u v y : ℝ) := u + (y-a) * ((v-u)/(b-a))

def cost (s m a b u v y : ℝ) :=
  y^(1-2*s) * (m * segment a b u v y ^ 2 + ((v-u)/(b-a))^2)

def work (s m a b u v : ℝ) := ∫ y in a..b, cost s m a b u v y

theorem segment_left (a b u v : ℝ) : segment a b u v a = u := by simp [segment]

theorem segment_right (hab : a < b) (u v : ℝ) : segment a b u v b = v := by
  rw [segment,mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  ring

theorem segment_deriv (a b u v y : ℝ) :
    HasDerivAt (segment a b u v) ((v-u)/(b-a)) y := by
  unfold segment
  convert ((((hasDerivAt_id' y).sub_const a).mul_const ((v-u)/(b-a))).const_add u) using 1
  ring

theorem work_integrable (hs : s ∈ Ioo (0:ℝ) 1) (m a b u v : ℝ) :
    IntervalIntegrable (cost s m a b u v) volume a b := by
  have h : IntervalIntegrable (fun r : ℝ => r^(1-2*s)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [hs.2])
  apply h.mul_continuousOn
  exact continuousOn_of_forall_continuousAt fun y _ =>
    (continuousAt_const.mul ((segment_deriv a b u v y).continuousAt.pow 2)).add continuousAt_const

theorem work_nonneg (hs : 0 ≤ m) (ha : 0 ≤ a) (hab : a ≤ b) (s u v : ℝ) :
    0 ≤ work s m a b u v := by
  apply intervalIntegral.integral_nonneg hab
  intro x hx
  have := ha.trans hx.1
  unfold cost
  positivity

theorem first_cell (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hb : b ∈ Icc 0 Y) :
    work s m 0 b (value s m Y b) (value s m Y b) ≤
      value s m Y b * (constant s - current s m Y b) := by
  have hY := hb.1.trans hb.2
  let k := value s m Y b
  let F (x : ℝ) := k * (-current s m Y x)
  let g (x : ℝ) := x^(1-2*s) * (k*m*value s m Y x)
  have cc := Icc_subset_Icc (show (0:ℝ) ≤ 0 from le_rfl) hb.2
  have hf : ContinuousOn F (Icc 0 b) :=
    continuousOn_const.mul ((current_cont hs hm hY).mono cc).neg
  have hg : IntervalIntegrable g volume 0 b := by
    have h : IntervalIntegrable (fun r : ℝ => r^(1-2*s)) volume 0 b :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith [hs.2])
    apply h.mul_continuousOn
    rw [uIcc_of_le hb.1]
    exact continuousOn_const.mul ((value_cont hs hm hY).mono cc)
  have hd (x : ℝ) (hx : x ∈ Ioo 0 b) : HasDerivAt F (g x) x := by
    unfold F g
    convert ((current_slope hs hm hx.1).neg.const_mul k) using 1
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1 hf hd hg
  have upper : F b - F 0 = k * (constant s - current s m Y b) := by
    unfold F
    rw [current_bottom hs hm hY]
    ring
  rw [show value s m Y b = k from rfl,← upper,← eq]
  apply intervalIntegral.integral_mono_on hb.1 (work_integrable hs _ _ _ _ _) hg
  intro x hx
  have h : k ≤ value s m Y x := value_anti hs hm hY (cc hx) hb hx.2
  have hn : 0 ≤ k := value_nonneg hs hm hb
  unfold g
  simp only [cost,segment,sub_self,zero_div,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.1 _)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (mul_nonneg hn hm.le))
  exact le_of_eq (by ring)

end NonLocalLib.Application.I6.Graded
