module

public import NonLocalLib.Application.S05Weight
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# S05 · Geometric reconstruction weight

Swap the two integrals in (2.2) on the positive half of the bond
distribution. The inner time integral is the fraction of a segment
to the left of the observation point.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S05.Reconstruction
open MeasureTheory Set Filter Topology

def sample (x t s : ℝ) : ℝ := if t*s < x then s^2 else 0

def weight (μ : Measure ℝ) (x : ℝ) := 2 * ∫ t in Ioo (0:ℝ) 1, ∫ s, sample x t s ∂μ

theorem fraction {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) :
    (∫ t in Ioo (0:ℝ) 1, sample x t s) = s * min s x := by
  rcases hs.eq_or_lt with rfl|h
  · simp [sample]
  have eq : (fun t => sample x t s) = (Iio (x/s)).indicator (fun _ => s^2) := by
    ext t
    simp only [sample,Set.indicator,mem_Iio,lt_div_iff₀ h]
  have cap : Ioo (0:ℝ) 1 ∩ Iio (x/s) = Ioo 0 (min 1 (x/s)) := by
    ext t
    simp only [mem_inter_iff,mem_Ioo,mem_Iio,lt_min_iff,and_assoc]
  rw [eq, setIntegral_indicator measurableSet_Iio, cap, setIntegral_const,
    Real.volume_real_Ioo_of_le (le_min zero_le_one (by positivity)), sub_zero, smul_eq_mul]
  rcases le_total s x with r|r
  · rw [min_eq_left r, min_eq_left ((one_le_div h).mpr r), one_mul, sq]
  · rw [min_eq_right r, min_eq_right ((div_le_one h).mpr r)]
    field_simp

theorem weight_eq {μ : Measure ℝ} [SFinite μ] {δ x : ℝ} (h : Half μ δ)
    (hx : 0 < x) : weight μ x = omega μ x := by
  let τ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  have : IsFiniteMeasure τ := by unfold τ; infer_instance
  have hm : Measurable (Function.uncurry (sample x)) := by
    exact Measurable.ite (measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const)
      (measurable_snd.pow_const 2) measurable_const
  have hi : Integrable (Function.uncurry (sample x)) (τ.prod μ) := by
    apply (h.square.comp_snd τ).mono' hm.aestronglyMeasurable
    filter_upwards with p
    change ‖sample x p.1 p.2‖ ≤ p.2^2
    rw [Real.norm_eq_abs]
    unfold sample
    split_ifs
    · exact (abs_of_nonneg (sq_nonneg p.2)).le
    · rw [abs_zero]
      exact sq_nonneg _
  unfold weight omega
  rw [integral_integral_swap hi]
  congr 1
  exact integral_congr_ae (h.support.mono fun _ hs => fraction hx hs.1)

end NonLocalLib.Application.S05.Reconstruction
