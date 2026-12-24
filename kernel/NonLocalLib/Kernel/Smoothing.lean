module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Smoothing by an integrable translation kernel

The argument uses translation invariance and a fixed integrable majorant.
It works with bounded measurable data, even if those data have jumps, and
does not use pointwise continuity of the field to prove its own continuity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Smoothing
open Set MeasureTheory Filter Topology

def average (k u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s, k s * u (x + s)

/-- Cancellation gives an integrable majorant for a family whose translates
need not share a common integrable bound. -/
theorem translate_L1 {k : ℝ → ℝ} (hk : Integrable k)
    (hc : ∀ᵐ s ∂volume, ContinuousAt k s) (a : ℝ) :
    Tendsto (fun x => ∫ y, |k (y - x) - k (y - a)|) (𝓝 a) (𝓝 0) := by
  let F (x y : ℝ) := |k (y - x)| - |k (y - x) - k (y - a)|
  have hi (x : ℝ) : Integrable (F x) :=
    (hk.comp_sub_right x).abs.sub ((hk.comp_sub_right x).sub (hk.comp_sub_right a)).abs
  have lim : Tendsto (fun x => ∫ y, F x y) (𝓝 a) (𝓝 (∫ y, |k (y - a)|)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => |k (y - a)|) (.of_forall fun x => (hi x).aestronglyMeasurable)
      (.of_forall fun x => .of_forall fun y => ?_) (hk.comp_sub_right a).abs ?_
    · rw [Real.norm_eq_abs]
      unfold F
      have h := abs_abs_sub_abs_le_abs_sub (k (y - x)) (k (y - x) - k (y - a))
      simpa only [sub_sub_cancel] using h
    · filter_upwards [(measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hc]
        with y hy
      have h : Tendsto (fun x => k (y - x)) (𝓝 a) (𝓝 (k (y - a))) :=
        hy.tendsto.comp (tendsto_const_nhds.sub (tendsto_id (α := ℝ)))
      simpa only [F, sub_self, abs_zero, sub_zero] using
        (h.abs.sub (h.sub_const (k (y - a))).abs)
  have eq (x : ℝ) : (∫ y, F x y) = (∫ y, |k y|) - (∫ y, |k (y - x) - k (y - a)|) := by
    unfold F
    have hdiff : Integrable (fun y => |k (y - x) - k (y - a)|) :=
      ((hk.comp_sub_right x).sub (hk.comp_sub_right a)).abs
    rw [integral_sub (hk.comp_sub_right x).abs hdiff,
      integral_sub_right_eq_self (fun y => |k y|) x]
  simp_rw [eq, integral_sub_right_eq_self (fun y => |k y|) a] at lim
  simpa only [sub_self, sub_sub_cancel] using lim.const_sub (∫ y, |k y|)

/-- Convolution with a bounded measurable field is continuous. The
integrable kernel may be discontinuous on a null set and may change sign. -/
theorem continuous_average {k u : ℝ → ℝ} (hk : Integrable k)
    (hc : ∀ᵐ s ∂volume, ContinuousAt k s) (hu : AEStronglyMeasurable u volume)
    {B : ℝ} (hb : ∀ᵐ y ∂volume, ‖u y‖ ≤ B) : Continuous (average k u) := by
  have eq (x : ℝ) : average k u x = ∫ y, k (y - x) * u y := by
    rw [average, ← integral_add_left_eq_self (fun y => k (y - x) * u y) x]
    simp only [add_sub_cancel_left]
  have hi (x : ℝ) : Integrable (fun y => k (y - x) * u y) :=
    (hk.comp_sub_right x).mul_bdd hu hb
  rw [continuous_iff_continuousAt]
  intro a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have lim := (translate_L1 hk hc a).mul_const B
  rw [zero_mul] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => norm_nonneg _) ?_
  intro x
  simp only [eq]
  rw [← integral_sub (hi x) (hi a), ← integral_mul_const]
  apply norm_integral_le_of_norm_le
    (((hk.comp_sub_right x).sub (hk.comp_sub_right a)).abs.mul_const B)
  filter_upwards [hb] with y hy
  simp only [Pi.sub_apply, ← sub_mul, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hy) (abs_nonneg _)

end NonLocalLib.Kernel.Smoothing
