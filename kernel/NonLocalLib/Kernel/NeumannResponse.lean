module

public import NonLocalLib.Kernel.NeumannProbe
public import NonLocalLib.Kernel.ReflectedLoad
public import NonLocalLib.Kernel.BondLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limit of the paired interval response

A centered smooth source is recovered by applying the paired regional
operator to its twice integrated Neumann probe. The second moment
suffices for the whole argument, including the one-sided portions of
the interval. No pointwise rate up to the boundary is asserted.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped Classical ContDiff RealInnerProductSpace

namespace NonLocalLib.Kernel.Neumann

open BondScale Isotropic ReflectedLoad

local notation "J" => Ioo (0 : ℝ) 1

def response (k q : ℝ → ℝ) (h x : ℝ) := ∫ s, weight k h s * pair q x s

variable {q k u : ℝ → ℝ} {M h x : ℝ} {δ : ℕ → ℝ}

theorem weight_meas (p : Profile ℝ k) (h : ℝ) : Measurable (weight k h) := by
  unfold weight scaled
  have := p.measurable
  fun_prop

theorem weight_nonneg (p : Profile ℝ k) (hh : 0 < h) (s : ℝ) : 0 ≤ weight k h s :=
  div_nonneg (p.nonneg _ (div_nonneg (abs_nonneg _) hh.le)) (by positivity)

theorem weight_zero (p : Profile ℝ k) (hh : 0 < h) {s : ℝ} (far : h < |s|) :
    weight k h s = 0 := by
  simp [weight, scaled, p.cutoff _ ((one_lt_div hh).mpr far)]

theorem finite_moment (p : Profile ℝ k) (hh : 0 < h) : Integrable (moment k h) := by
  by_contra bad
  have eq := normalized p hh
  rw [integral_undef bad] at eq
  exact zero_ne_one eq

theorem edge_meas (hq : Continuous q) : Measurable (Function.uncurry (edge q)) := by
  have v := (probe_continuous hq).measurable
  have plus : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := measurable_fst.add measurable_snd
  exact Measurable.ite (plus measurableSet_Ioo)
    ((v.comp measurable_fst).sub (v.comp plus)) measurable_const

theorem pair_meas (hq : Continuous q) : Measurable (Function.uncurry (pair q)) :=
  (edge_meas hq).add ((edge_meas hq).comp (measurable_fst.prodMk measurable_snd.neg))

theorem response_meas (p : Profile ℝ k) (hq : Continuous q) (h : ℝ) :
    Measurable (response k q h) :=
  (((weight_meas p h).comp measurable_snd).mul (pair_meas hq)).stronglyMeasurable
    |>.integral_prod_right' |>.measurable

theorem kernel_bound (p : Profile ℝ k) (b : Bounds q M) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ J) (s : ℝ) :
    ‖weight k h s * pair q x s‖ ≤ 5 * M * moment k h s := by
  rcases le_or_gt |s| h with near | far
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg p hh.1 _)]
    exact (mul_le_mul_of_nonneg_left (b.pair_bound hx (near.trans hh.2))
      (weight_nonneg p hh.1 _)).trans_eq (by unfold moment; ring)
  · simp [moment, weight_zero p hh.1 far]

theorem response_bound (p : Profile ℝ k) (b : Bounds q M) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ J) : |response k q h x| ≤ 5 * M := by
  rw [response, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le ((finite_moment p hh.1).const_mul _)
    (Eventually.of_forall (kernel_bound p b hh hx))).trans_eq
  rw [integral_const_mul, normalized p hh.1, mul_one]

theorem interior_estimate (p : Profile ℝ k) (b : Bounds q M)
    (hh : h ∈ Ioc (0 : ℝ) 1) (hx : x ∈ J) (left : h < x) (right : h < 1 - x) :
    |response k q h x - center q x| ≤ 2 * M * h := by
  have im := finite_moment p hh.1
  have integr : Integrable (fun s => weight k h s * pair q x s) :=
    (im.const_mul _).mono' (((weight_meas p h).mul
      ((pair_meas b.cont).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall (kernel_bound p b hh hx))
  have identity : center q x = ∫ s, center q x * moment k h s := by
    rw [integral_const_mul, normalized p hh.1, mul_one]
  rw [response, identity, ← integral_sub integr (im.const_mul _), ← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le (im.const_mul (2 * M * h)) _)
  · rw [integral_const_mul, normalized p hh.1, mul_one]
  filter_upwards with s
  rcases le_or_gt |s| h with near | far
  · obtain ⟨l, r⟩ := abs_le.mp near
    have hp : x + s ∈ J :=
      ⟨by linarith only [l, left], by linarith only [r, right]⟩
    have hm : x + -s ∈ J :=
      ⟨by linarith only [r, left], by linarith only [l, right]⟩
    have err := b.interior hp hm
    rw [pow_succ |s| 2, sq_abs, ← mul_assoc (2 * M) (s ^ 2)] at err
    have bound := err.trans (mul_le_mul_of_nonneg_left near
      (mul_nonneg (mul_nonneg zero_le_two b.pos) (sq_nonneg s)))
    unfold moment
    rw [Real.norm_eq_abs, mul_left_comm (center q x), ← mul_sub, abs_mul,
      abs_of_nonneg (weight_nonneg p hh.1 s)]
    exact (mul_le_mul_of_nonneg_left bound (weight_nonneg p hh.1 s)).trans_eq (by ring)
  · simp [moment, weight_zero p hh.1 far]

theorem response_limit (p : Profile ℝ k) (b : Bounds q M) (pos : ∀ n, 0 < δ n)
    (lim : Tendsto δ atTop (𝓝 0)) (hx : x ∈ J) :
    Tendsto (fun n => response k q (δ n) x) atTop (𝓝 (center q x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun n => 2 * M * δ n)
  · filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one), lim.eventually (gt_mem_nhds hx.1),
      lim.eventually (gt_mem_nhds (sub_pos.mpr hx.2))] with n small l r
    rw [Real.norm_eq_abs]
    exact interior_estimate p b ⟨pos n, small.le⟩ hx l r
  · simpa using lim.const_mul (2 * M)

theorem square_on {v : ℝ → ℝ} {A : ℝ} (m : Measurable v)
    (bound : ∀ x ∈ J, |v x| ≤ A) : Square ((J).indicator v) := by
  have im : Measurable ((J).indicator v) := m.indicator measurableSet_Ioo
  refine ⟨im, ?_⟩
  apply ((integrableOn_const (C := A ^ 2) measure_Ioo_lt_top.ne).integrable_indicator
    measurableSet_Ioo).mono' (im.pow_const (2 : ℕ)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : x ∈ J
  · rw [indicator_of_mem hx, indicator_of_mem hx, ← sq_abs (v x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (bound x hx) 2
  · simp [hx]

theorem response_strong (p : Profile ℝ k) (b : Bounds q M)
    (pos : ∀ n, δ n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (square_on (response_meas p b.cont (δ n))
      (fun _ hx => response_bound p b (pos n) hx)).asLp) atTop
        (𝓝 (square_on (center_continuous b.cont).measurable (fun x _ => b.bounded x)).asLp) := by
  let w (n : ℕ) := (J).indicator (response k q (δ n))
  let v := (J).indicator (center q)
  have hw (n : ℕ) : Square (w n) :=
    square_on (response_meas p b.cont (δ n)) (fun _ hx => response_bound p b (pos n) hx)
  have hv : Square v := square_on (center_continuous b.cont).measurable (fun x _ => b.bounded x)
  let D (n : ℕ) (x : ℝ) := (w n x - v x) ^ 2
  have md (n : ℕ) : AEStronglyMeasurable (D n) volume :=
    (((hw n).measurable.sub hv.measurable).pow_const (2 : ℕ)).aestronglyMeasurable
  have bound (n : ℕ) : ∀ᵐ x, ‖D n x‖ ≤ (J).indicator (fun _ => (6 * M) ^ 2) x := by
    filter_upwards with x
    unfold D w v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ J
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, ← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      apply (abs_sub _ _).trans
      linarith only [response_bound p b (pos n) hx, b.bounded x]
    · simp [hx]
  have zero : ∀ᵐ x, Tendsto (fun n => D n x) atTop (𝓝 0) := by
    filter_upwards with x
    by_cases hx : x ∈ J
    · have r := response_limit p b (fun n => (pos n).1) lim hx
      simpa [D, v, w, hx] using (r.sub (tendsto_const_nhds (x := center q x))).pow 2
    · simp [D, v, w, hx]
  have sq_lim := tendsto_integral_of_dominated_convergence (F := D) (f := fun _ => 0)
    _ md ((integrableOn_const (C := (6 * M) ^ 2) measure_Ioo_lt_top.ne).integrable_indicator
      measurableSet_Ioo) bound zero
  rw [integral_zero] at sq_lim
  have ds : Tendsto (fun n => dist (hw n).asLp hv.asLp ^ 2) atTop (𝓝 0) := by
    simp_rw [dist_sq]
    exact sq_lim
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using ds.sqrt

theorem restrict_right (u v : ℝ → ℝ) :
    (∫ x, u x * (J).indicator v x) = ∫ x in J, u x * v x := by
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ J <;> simp [h]

theorem response_test (p : Profile ℝ k) (b : Bounds q M)
    (pos : ∀ n, δ n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto δ atTop (𝓝 0))
    {w : ℕ → ℝ → ℝ} {g : Lp ℝ 2 (volume : Measure ℝ)} (hw : ∀ n, Square (w n))
    (sol : Tendsto (fun n => (hw n).asLp) atTop (𝓝 g)) :
    Tendsto (fun n => ∫ x in J, w n x * response k q (δ n) x) atTop
      (𝓝 (∫ x in J, g x * center q x)) := by
  have t := sol.inner (𝕜 := ℝ) (response_strong p b pos lim)
  simpa only [Square.test, test_lp g, restrict_right] using t

end NonLocalLib.Kernel.Neumann
