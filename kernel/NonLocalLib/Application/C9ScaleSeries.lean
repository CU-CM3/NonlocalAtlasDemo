module

public import NonLocalLib.Application.C9RotationRiesz
public import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A subprobability expansion of the fractional high-pass multiplier
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Scale
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


def coeff (a : ℝ) (i : ℕ) := Ring.choose a (i+1) * (-1:ℝ)^i
def residue (a : ℝ) (k : ℕ) := Ring.choose (a-1) k * (-1:ℝ)^k

theorem residue_step (a : ℝ) (k : ℕ) : residue a (k+1) = residue a k - coeff a k := by
  have h := Ring.choose_succ_succ (a-1) k
  rw [sub_add_cancel] at h
  rw [residue,residue,coeff,h,pow_succ]
  ring

theorem coeff_eq (a : ℝ) (k : ℕ) : ((k:ℝ)+1)*coeff a k = a * residue a k := by
  have h := Ring.choose_smul_choose a (show 1 ≤ k+1 by omega)
  simp [nsmul_eq_mul] at h
  rw [coeff,residue,← mul_assoc,h,mul_assoc]

theorem residue_nn (_ha : 0 ≤ a) (hl : a ≤ 1) (k : ℕ) : 0 ≤ residue a k := by
  induction k with
  | zero => simp [residue]
  | succ k ih =>
    rw [residue_step,sub_nonneg]
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
    rw [coeff_eq]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) k]) ih

theorem coeff_nn (ha : 0 ≤ a) (hl : a ≤ 1) (k : ℕ) : 0 ≤ coeff a k := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < (k:ℝ)+1 by positivity)
  rw [coeff_eq]
  exact mul_nonneg ha (residue_nn ha hl _)

theorem coeff_sum (ha : 0 ≤ a) (hl : a ≤ 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, coeff a i ≤ 1 := by
  have h : ∑ i ∈ Finset.range k, coeff a i = 1 - residue a k := by
    induction k with
    | zero => simp [residue]
    | succ k ih => rw [Finset.sum_range_succ,ih,residue_step]; ring
  rw [h]
  exact sub_le_self _ (residue_nn ha hl _)

theorem expansion (a : ℝ) {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun i => coeff a i * x^(i+1)) (1 - (1-x)^a) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=a)).hasSum
    (y:=-x) (by
      have h' : ‖x‖₊ < 1 := by
        rw [← NNReal.coe_lt_coe,coe_nnNorm,NNReal.coe_one,Real.norm_eq_abs,abs_of_nonneg hx]
        exact h1
      simpa [eNorm_eq_nnNorm] using! h')
  have hh := ((hasSum_nat_add_iff' 1).mpr h).neg
  simp only [Finset.range_one,Finset.sum_singleton,binomialSeries_apply,smul_eq_mul,
    List.ofFn_const,List.prod_replicate,Ring.choose_zero_right,
    pow_zero,one_mul,zero_add,neg_sub] at hh
  rw [← sub_eq_add_neg] at hh
  refine hh.congr_fun ?_
  intro i
  rw [neg_pow,coeff,pow_succ (-1:ℝ)]
  ring

end NonLocalLib.Application.C9.Scale
