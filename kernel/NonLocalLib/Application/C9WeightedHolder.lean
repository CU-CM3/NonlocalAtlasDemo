module

public import NonLocalLib.Application.C9WeightedBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The general integral estimate for two nonnegative powers
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Weighted
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c d C t r : ℝ}
local notation "X" => Space n

open C9.Embedding Scale Rotation
open Dirichlet hiding far
open C10.Inversion (area)
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


theorem root_mem (hr : 0 < r) (hi : Integrable f) (hf : ∀ x, 0 ≤ f x) :
    InP r (fun x => f x ^ r⁻¹) := by
  have h := (hi.1.aemeasurable.pow_const r⁻¹).aestronglyMeasurable
  rw [mem_iff hr h]
  apply hi.congr
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf x) _),Real.rpow_inv_rpow (hf x) hr.ne']

theorem roots (h : r.HolderConjugate a)
    (hi : Integrable f) (hj : Integrable v) (hf : ∀ x, 0 ≤ f x) (hv : ∀ x, 0 ≤ v x) :
    (∫ x, f x^a⁻¹ * v x^r⁻¹) ≤ (∫ x, f x)^a⁻¹ * (∫ x, v x)^r⁻¹ := by
  have hr := exp_pos h
  have ha := exp_pos h.symm
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg h.symm
    (ae_of_all _ fun x => Real.rpow_nonneg (hf x) a⁻¹)
    (ae_of_all _ fun x => Real.rpow_nonneg (hv x) r⁻¹)
    (root_mem ha hi hf) (root_mem hr hj hv)
  simpa only [Real.rpow_inv_rpow (hf _) ha.ne',Real.rpow_inv_rpow (hv _) hr.ne',one_div] using he

theorem roots_power (h : r.HolderConjugate a) (hi : Integrable f) (hj : Integrable v)
    (hf : ∀ x, 0 ≤ f x) (hv : ∀ x, 0 ≤ v x) (hb : (∫ x, f x) ≤ C) :
    (∫ x, f x^a⁻¹ * v x^r⁻¹)^r ≤ C^(a⁻¹*r) * ∫ x, v x := by
  have hr := exp_pos h
  have ha := exp_pos h.symm
  have hc := (integral_nonneg hf).trans hb
  have hV : 0 ≤ ∫ x, v x := integral_nonneg hv
  have he := (roots h hi hj hf hv).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (integral_nonneg hf) hb (by positivity)) (Real.rpow_nonneg hV _))
  have h1 : 0 ≤ ∫ x, f x^a⁻¹ * v x^r⁻¹ :=
    integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (hf x) _) (Real.rpow_nonneg (hv x) _)
  refine (Real.rpow_le_rpow h1 he hr.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hc,
    Real.rpow_inv_rpow hV hr.ne']

end NonLocalLib.Application.C9.Weighted
