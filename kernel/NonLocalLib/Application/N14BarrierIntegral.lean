module

public import NonLocalLib.Application.N14ShrinkingCell
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N14 · From the limiting barrier integral to the discrete infinite row

A nonnegative step function on intervals of length 2h has integral
bounded by the actual discrete moment. Fatou's lemma and the strict
margin give the small-mesh lower bound for both rules.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N14.Quadrature

open Real Set MeasureTheory Filter Topology

def staircase (q : Bool) (a h : ℝ) : ℝ → ENNReal :=
  (Ioi (0:ℝ)).indicator (fun y => ENNReal.ofReal (height q a h (cell h y)))

theorem staircase_meas (q : Bool) (a h : ℝ) : Measurable (staircase q a h) := by
  have m : Measurable (fun k => ENNReal.ofReal (height q a h k)) := measurable_of_countable _
  have mf : Measurable (cell h) := (measurable_id.div_const _).nat_floor
  exact (m.comp mf).indicator measurableSet_Ioi

theorem staircase_limit (q : Bool) (a : ℝ) {y : ℝ} (hn : y ≠ 2) :
    Tendsto (fun h => staircase q a h y) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (factor a * density a y))) := by
  rcases le_or_gt y 0 with hy|hy
  · simp only [staircase, indicator_of_notMem (show y ∉ Ioi (0:ℝ) from not_lt.mpr hy),
      density_zero a hy, mul_zero, ENNReal.ofReal_zero]
    exact tendsto_const_nhds
  · simp only [staircase, indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy)]
    exact ENNReal.tendsto_ofReal (height_limit q a hy hn)

def piece (q : Bool) (a h : ℝ) (k : ℕ) : ℝ → ENNReal :=
  (Ico ((k:ℝ)*(2*h)) (((k:ℝ)+1)*(2*h))).indicator
    (fun _ => ENNReal.ofReal (height q a h k))

theorem stair_le (q : Bool) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫⁻ y, staircase q a h y) ≤ ∑' k, ∫⁻ y, piece q a h k y := by
  have hm (k : ℕ) : AEMeasurable (piece q a h k) volume :=
    (measurable_const.indicator measurableSet_Ico).aemeasurable
  rw [← lintegral_tsum hm]
  apply lintegral_mono
  intro y
  rcases le_or_gt y 0 with hy|hy
  · rw [staircase, indicator_of_notMem (not_lt.mpr hy : y ∉ Ioi 0)]
    exact zero_le
  apply le_trans _ (le_tsum (fun k => piece q a h k y) (cell h y))
  rw [staircase, indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy), piece,
    indicator_of_mem ((cell_mem hh hy.le _).mp rfl)]

theorem piece_value (q : Bool) {a h : ℝ} (ha : 0 < a) (hb : a < 2) (hh : 0 < h) (k : ℕ) :
    (∫⁻ y, piece q a h k y) = ENNReal.ofReal (height q a h k * (2*h)) := by
  unfold piece
  rw [lintegral_indicator measurableSet_Ico, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ico, show ((k:ℝ)+1)*(2*h) - k*(2*h) = 2*h by ring,
    ENNReal.ofReal_mul (height_nonneg q ha hb hh k)]

theorem eventual_barrier (q : Bool) {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 1 < ∑' k, height q a h k * (2*h) := by
  have mul_int := (density_integrable ha hb).const_mul (factor a)
  have mul_nn : 0 ≤ᵐ[volume] (fun y => factor a * density a y) :=
    Eventually.of_forall fun y => mul_nonneg (factor_pos ha hb).le (density_positive a y)
  have hl := lintegral_liminf_le (μ := volume) (u := 𝓝[>] (0:ℝ))
    (f := staircase q a) (staircase_meas q a)
  have he : (∫⁻ y, liminf (fun h => staircase q a h y) (𝓝[>] (0:ℝ))) =
      ENNReal.ofReal (factor a * ∫ y, density a y) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal mul_int mul_nn]
    apply lintegral_congr_ae
    filter_upwards [volume.ae_ne (2:ℝ)] with y hy
    exact (staircase_limit q a hy).liminf_eq
  rw [he] at hl
  have strict := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr
    (density_margin ha hb)).trans_le hl
  filter_upwards [self_mem_nhdsWithin, eventually_lt_of_lt_liminf strict] with h hh gt
  have hh' : 0 < h := hh
  have hlt := gt.trans_le (stair_le q a hh')
  simp_rw [piece_value q ha hb hh'] at hlt
  have nn (k) : 0 ≤ height q a h k * (2*h) :=
    mul_nonneg (height_nonneg q ha hb hh' k) (by positivity)
  rw [← ENNReal.ofReal_tsum_of_nonneg nn ((height_sum q ha hb hh').mul_right _)] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mp hlt

end NonLocalLib.Application.N14.Quadrature
