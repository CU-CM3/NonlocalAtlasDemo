module

public import NonLocalLib.Application.I6GradedFirst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of the affine interpolation error on a positive layer
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}


theorem osc_bound {f g : ℝ → ℝ} {C z : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc a b, |g x| ≤ C) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
    |f y - f z| ≤ C * (b-a) := by
  have h := (convex_Icc (𝕜:=ℝ) a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=g) (C:=C) (fun x hx => (hd x hx).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hg x hx) hz hy
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact abs_sub_le_iff.mpr ⟨by linarith [hy.2,hz.1],by linarith [hy.1,hz.2]⟩

def bound (s a : ℝ) := verticalConstant s * a ^ (2*s-2)

theorem bound_pos (hs : s ∈ Ioo (0:ℝ) 1) (ha : 0 < a) : 0 < bound s a :=
  mul_pos (vertical_pos hs) (Real.rpow_pos_of_pos ha _)

theorem slope_gap (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ Y) (hy : y ∈ Icc a b) :
    |(value s m Y b - value s m Y a) / (b-a) - slope s m Y y| ≤ bound s a * (b-a) := by
  have cc := Icc_subset_Icc ha.le hb
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope (value s m Y) (slope s m Y) hab
    ((value_cont hs hm (ha.le.trans (hab.le.trans hb))).mono cc)
    (fun x hx => value_slope hs hm (ha.trans hx.1))
  rw [← h]
  apply osc_bound (g:=curvature s m Y) (bound_pos hs ha).le _ _ (Ioo_subset_Icc_self hz) hy
  · exact fun x hx => slope_deriv hs hm (ha.trans_le hx.1)
  intro x hx
  exact (curvature_bound hs hm (show x ∈ Ioc 0 Y from ⟨ha.trans_le hx.1,hx.2.trans hb⟩)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx.1
      (by linarith [hs.2])) (vertical_pos hs).le)

theorem segment_gap (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ Y) (hy : y ∈ Icc a b) :
    |segment a b (value s m Y a) (value s m Y b) y - value s m Y y| ≤
      bound s a * (b-a) * (b-a) := by
  let f (x : ℝ) := segment a b (value s m Y a) (value s m Y b) x - value s m Y x
  let g (x : ℝ) := (value s m Y b - value s m Y a) / (b-a) - slope s m Y x
  have hf (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt f (g x) x :=
    (segment_deriv _ _ _ _ _).sub (value_slope hs hm (ha.trans_le hx.1))
  have h := osc_bound (mul_nonneg (bound_pos hs ha).le (sub_nonneg.mpr hab.le)) hf
    (fun _ hx => slope_gap hs hm ha hab hb hx) hy (left_mem_Icc.mpr hab.le)
  simpa only [f,segment_left,sub_self,sub_zero] using h

end NonLocalLib.Application.I6.Graded
