module

public import NonLocalLib.Application.S05
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# S05 · Geometric reconstruction in the transition interval

Du, Li, Lu and Tian, arXiv:1704.00348v2 (2017), equations (2.2)–(2.4)
and (2.14)–(2.17). The measure μ represents the positive half of the
kernel. Only its second moment needs to be integrable near zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S05.Reconstruction
open MeasureTheory Set Filter Topology NonLocalLib.Kernel.Directional

variable {μ : Measure ℝ} {δ x : ℝ}

def omega (μ : Measure ℝ) (x : ℝ) := 2 * ∫ s, s * min s x ∂μ
def tail (μ : Measure ℝ) (x : ℝ) := μ.restrict (Ioi x)

structure Half (μ : Measure ℝ) (δ : ℝ) : Prop where
  support : ∀ᵐ s ∂μ, s ∈ Icc 0 δ
  square : Integrable (fun s => s^2) μ
  mass : (∫ s, s^2 ∂μ) = 1/2

theorem Half.integrable (h : Half μ δ) (hx : 0 < x) :
    Integrable (fun s => s * min s x) μ := by
  apply h.square.mono' ((measurable_id.mul (measurable_id.min measurable_const)).aestronglyMeasurable)
  filter_upwards [h.support] with s hs
  change ‖s * min s x‖ ≤ s ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 (le_min hs.1 hx.le)), sq]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) hs.1

theorem Half.first (h : Half μ δ) (hx : 0 < x) :
    Integrable (fun s => s) (tail μ x) := by
  apply (h.square.integrableOn.div_const x).mono' measurable_id.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have pos := hx.trans (show x < s from hs)
  change ‖s‖ ≤ s^2 / x
  rw [Real.norm_eq_abs, abs_of_pos pos, le_div_iff₀ hx, sq]
  exact mul_le_mul_of_nonneg_left (le_of_lt hs) pos.le

theorem omega_formula (h : Half μ δ) (hx : 0 < x) :
    omega μ x = 1 - 2 * (∫ s, s^2 ∂tail μ x) + 2*x*(∫ s, s ∂tail μ x) := by
  let t : ℝ → ℝ := fun s => x*s - s^2
  have hi : Integrable t (tail μ x) := ((h.first hx).const_mul x).sub h.square.integrableOn
  have ht : Integrable ((Ioi x).indicator t) μ := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  have he : ∀ s : ℝ, s * min s x = s^2 + (Ioi x).indicator t s := by
    intro s
    by_cases r : x < s
    · rw [min_eq_right r.le, indicator_of_mem (mem_Ioi.mpr r)]
      unfold t
      ring
    · rw [min_eq_left (le_of_not_gt r), indicator_of_notMem (show s ∉ Ioi x from r), add_zero, sq]
  unfold omega
  simp_rw [he]
  rw [integral_add h.square ht, h.mass, integral_indicator measurableSet_Ioi]
  change 2 * (1/2 + ∫ s, x*s - s^2 ∂tail μ x) = _
  rw [integral_sub ((h.first hx).const_mul _) (show Integrable (fun s => s^2) (tail μ x) from
    h.square.integrableOn), integral_const_mul]
  ring

lemma min_nonexpansive (s a b : ℝ) : |min s a - min s b| ≤ |a-b| := by
  have y := le_abs_self (a-b)
  have z := neg_le_abs (a-b)
  have w := abs_nonneg (a-b)
  rcases le_total s a with e|e <;> rcases le_total s b with d|d
  · rw [min_eq_left e, min_eq_left d, sub_self, abs_zero]
    exact w
  · rw [min_eq_left e, min_eq_right d]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [min_eq_right e, min_eq_left d]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [min_eq_right e, min_eq_right d]

lemma local_lip {s : ℝ} (hs : 0 ≤ s) (hx : 0 < x) :
    LipschitzOnWith (Real.nnabs (s^2 / (x/2)))
      (fun a => s * min s a) (Ioi (x/2)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hs]
  change s * |min s a - min s b| ≤ |s^2 / (x/2)| * |a-b|
  rw [abs_of_nonneg (by positivity : 0 ≤ s^2 / (x/2))]
  rcases le_total s (x/2) with e|e
  · rw [min_eq_left (e.trans (le_of_lt ha)), min_eq_left (e.trans (le_of_lt hb)),
      sub_self, abs_zero, mul_zero]
    positivity
  · have h : s ≤ s^2 / (x/2) := by
      rw [le_div_iff₀ (by positivity : 0 < x/2), sq]
      exact mul_le_mul_of_nonneg_left e hs
    exact mul_le_mul h (min_nonexpansive s a b) (abs_nonneg _) (by positivity)

theorem omega_derivative (h : Half μ δ) (hx : 0 < x) (ha : ∀ᵐ s ∂μ, s ≠ x) :
    HasDerivAt (omega μ) (2 * ∫ s, s ∂tail μ x) x := by
  let F := fun a s : ℝ => s * min s a
  let D := (Ioi x).indicator (fun s => s)
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ :=
    Eventually.of_forall fun _ =>
      (measurable_id.mul (measurable_id.min measurable_const)).aestronglyMeasurable
  have hd : AEStronglyMeasurable D μ :=
    (measurable_id.indicator measurableSet_Ioi).aestronglyMeasurable
  have dr : ∀ᵐ s ∂μ, HasDerivAt (F · s) (D s) x := by
    filter_upwards [ha] with s ne
    unfold D
    rcases ne.lt_or_gt with lt|gt
    · rw [indicator_of_notMem (show s ∉ Ioi x from not_lt.mpr lt.le)]
      apply (hasDerivAt_const x (s*s)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds lt] with y hy
      exact congrArg (s * ·) (min_eq_left (le_of_lt hy))
    · rw [indicator_of_mem (mem_Ioi.mpr gt)]
      have d := (hasDerivAt_id' x).const_mul s
      rw [mul_one] at d
      apply d.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds gt] with y hy
      exact congrArg (s * ·) (min_eq_right (le_of_lt hy))
  have hL : ∀ᵐ s ∂μ, LipschitzOnWith (Real.nnabs (s^2 / (x/2))) (F · s) (Ioi (x/2)) :=
    h.support.mono fun s hs => local_lip hs.1 hx
  have d := (hasDerivAt_integral_of_dominated_loc_of_lip
    (Ioi_mem_nhds (half_lt_self hx)) hm (h.integrable hx) hd hL (h.square.div_const (x/2)) dr).2
  unfold D at d
  rw [integral_indicator measurableSet_Ioi] at d
  exact d.const_mul 2

end NonLocalLib.Application.S05.Reconstruction
