module

public import NonLocalLib.Application.F5Layer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-!
# F5 · vanishing cost of the ends

The end error per unit height is controlled by the integrable
truncation of the base kernel by min(1,‖x-y‖). No boundedness or
regularity of the phases themselves is needed.
-/

namespace NonLocalLib.Application.F5Ends
open MeasureTheory Set Filter Topology NonLocalLib.Application.F5 NonLocalLib.Application.F5Vertical
open NonLocalLib.Application.F5Marginal NonLocalLib.Application.F5Layer
open scoped ENNReal

variable {n : ℕ} [NeZero n] {s L : ℝ} {B E F : Set (Space n)}
local notation "R" => Space n
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)

def cap (s : ℝ) (z : R) := weight n s ‖z‖ * ENNReal.ofReal (min 1 ‖z‖)

def half (s : ℝ) (B : Set R) (p : R × R) :=
  B.indicator (fun _ => cap s (p.2-p.1)) p.1

omit [NeZero n] in
theorem cap_meas (s : ℝ) : Measurable (cap s : R → ℝ≥0∞) := by
  unfold cap weight
  fun_prop

omit [NeZero n] in
theorem half_meas (s : ℝ) (hb : MeasurableSet B) : Measurable (half s B) := by
  exact ((cap_meas s).comp (measurable_snd.sub measurable_fst)).indicator (measurable_fst hb)

omit [NeZero n] in
theorem error_meas (s L : ℝ) (hb : MeasurableSet B) : Measurable (error s L B) := by
  have h := bit_meas (touches_meas hb)
  unfold error weight
  fun_prop

theorem cap_finite (hs : 0 < s) (h₁ : s < 1) : (∫⁻ z : R, cap s z) ≠ ∞ := by
  have h := NonLocalLib.Kernel.Fractional.majorant_integrable (E := R) (μ := volume)
    hs h₁ 1 1 1
  rw [show Module.finrank ℝ R = n by simp [Space]] at h
  refine ne_top_of_le_ne_top h.hasFiniteIntegral.ne (lintegral_mono fun z => ?_)
  dsimp only
  rw [cap, weight, ← ENNReal.ofReal_mul (by positivity), NonLocalLib.Kernel.Fractional.majorant,
    one_mul, Real.eNorm_eq_ofReal (by split <;> positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_comm,one_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  split
  · exact min_le_right (1:ℝ) ‖z‖
  exact (min_le_left _ _).trans (by norm_num)

theorem half_finite (hs : 0 < s) (h₁ : s < 1) (hb : MeasurableSet B)
    (hB : Bornology.IsBounded B) : (∫⁻ p, half s B p ∂ν) ≠ ∞ := by
  rw [lintegral_prod _ (half_meas s hb).aemeasurable]
  have eq (x : R) : (∫⁻ y : R, half s B (x,y)) =
      B.indicator (fun _ => ∫⁻ z : R, cap s z) x := by
    by_cases hx : x ∈ B
    · simp only [half,indicator_of_mem hx]
      exact lintegral_sub_right_eq_self _ x
    simp [half,hx]
  simp_rw [eq]
  rw [lintegral_indicator_const hb]
  exact ENNReal.mul_ne_top (cap_finite hs h₁) hB.measure_lt_top.ne

theorem error_finite (hs : 0 < s) (h₁ : s < 1) (hb : MeasurableSet B)
    (hB : Bornology.IsBounded B) : (∫⁻ p, error s 1 B p ∂ν) ≠ ∞ := by
  have h := half_finite hs h₁ hb hB
  refine ne_top_of_le_ne_top (b := ∫⁻ p, half s B p + half s B p.swap ∂ν) ?_ ?_
  · rw [lintegral_add_left (half_meas s hb), lintegral_prod_swap]
    exact ENNReal.add_ne_top.mpr ⟨h,h⟩
  refine lintegral_mono fun p => ?_
  by_cases hx : p.1 ∈ B <;> by_cases hy : p.2 ∈ B <;>
    simp [error, half, cap, bit_eq, touches, hx, hy, norm_sub_rev p.2 p.1]

omit [NeZero n] in
theorem per_length (s : ℝ) (B : Set R) (hL : 1 ≤ L) (p : R × R) :
    ENNReal.ofReal (1/L) * error s L B p ≤ error s 1 B p := by
  have hl := zero_lt_one.trans_le hL
  unfold error
  rw [← mul_assoc, mul_left_comm (ENNReal.ofReal (1/L)),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) _
  rw [one_div,inv_mul_le_iff₀ hl]
  rcases le_total 1 ‖p.1-p.2‖ with h|h
  · rw [min_eq_left h,mul_one]
    exact min_le_left _ _
  rw [min_eq_right h]
  exact (min_le_right _ _).trans (le_mul_of_one_le_left (norm_nonneg _) hL)

omit [NeZero n] in
theorem per_limit (s : ℝ) (B : Set R) (p : R × R) :
    Tendsto (fun L : ℝ => ENNReal.ofReal (1/L) * error s L B p) atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℝ => ENNReal.ofReal (1/L)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
      (show Tendsto (fun L : ℝ => L) atTop atTop from tendsto_id) (a := (1:ℝ)))
  have hv : error s ‖p.1-p.2‖ B p ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have H := ENNReal.Tendsto.mul ht (Or.inr hv) tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop ‖p.1-p.2‖] with L hL
  simp [error,min_eq_right hL]

theorem limit (hs : 0 < s) (h₁ : s < 1) (hb : MeasurableSet B)
    (hB : Bornology.IsBounded B) :
    Tendsto (fun L : ℝ => ENNReal.ofReal (1/L) * ∫⁻ p, error s L B p ∂ν) atTop (𝓝 0) := by
  have H : Tendsto (fun L : ℝ => ∫⁻ p, ENNReal.ofReal (1/L) * error s L B p ∂ν)
      atTop (𝓝 (∫⁻ _ : R × R, (0:ℝ≥0∞) ∂ν)) :=
    tendsto_lintegral_filter_of_dominated_convergence (error s 1 B)
      (Eventually.of_forall fun _ => measurable_const.mul (error_meas _ _ hb))
      ((eventually_ge_atTop 1).mono fun _ hL => Eventually.of_forall (per_length s B hL))
      (error_finite hs h₁ hb hB) (Eventually.of_forall (per_limit s B))
  simpa only [lintegral_zero, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using H

end NonLocalLib.Application.F5Ends
