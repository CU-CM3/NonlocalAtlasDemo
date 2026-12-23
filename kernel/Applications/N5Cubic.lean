module

public import Applications.N5Compatibility
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A fitted asymmetric stencil for an even kernel

Independent example, not an experimental data set or a paper claim.
Use a real interval of radius δ, the kernel 1/δ inside it and the
material factor δ^(-2). A quadratic rule at relative offsets
-1/2, 0 and 3/4 is unisolvent, positive and asymmetric. The exact
continuum operator applied to x³ is -2x. The asymmetry leaves a
nonzero cubic error even though the quadratic moments match.
-/

@[expose] public section
noncomputable section
namespace Applications.N5Cubic
open MeasureTheory Metric Matrix NonlocalKernel.MinimumNorm
  NonlocalKernel.SingularQuadrature Applications.N5MinimumNorm
  Applications.N5Repair Applications.N5Compatibility

abbrev J := Fin 3

def cubic (x : ℝ) : ℝ := x ^ 3
def source (x : ℝ) : ℝ := -2 * x
def kernel (δ _x _y : ℝ) : ℝ := 1 / δ
def offset : J → ℝ := ![-1/2, 0, 3/4]
def node (δ x : ℝ) (j : J) : ℝ := x + δ * offset j
def weight (δ : ℝ) : J → ℝ := ![16*δ/15, 2*δ/9, 32*δ/45]
def basis (δ x : ℝ) (i : J) (y : ℝ) : ℝ := ((y-x)/δ) ^ i.val
def taylor (x y : ℝ) : ℝ := -3*x^2*(y-x) - 3*x*(y-x)^2

variable {δ : ℝ}

theorem inside (hd : 0 < δ) (x : ℝ) (j : J) : node δ x j ∈ ball x δ := by
  rw [mem_ball, Real.dist_eq, abs_lt]
  fin_cases j <;> norm_num [node, offset] <;> first | exact hd | constructor <;> linarith

theorem weight_pos (hd : 0 < δ) (j : J) : 0 < weight δ j := by
  fin_cases j <;> norm_num [weight] <;> positivity

theorem relative_moment (hd : 0 < δ) (x : ℝ) (i : J) :
    (∫ y in ball x δ, basis δ x i y) =
      (δ ^ (i.val + 1) - (-δ) ^ (i.val + 1)) / (i.val + 1 : ℝ) / δ ^ i.val := by
  simp only [Real.ball_eq_Ioo, basis, div_pow]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le
    (show x-δ ≤ x+δ by linarith), intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun y => y ^ i.val) x,
    integral_pow, add_sub_cancel_left, show x-δ-x = -δ by ring]

theorem moments_eq (hd : 0 < δ) (x : ℝ) :
    moments (basis δ x) (volume.restrict (ball x δ)) = ![2*δ, 0, 2*δ/3] := by
  funext i
  rw [moments, relative_moment hd]
  fin_cases i <;> norm_num <;> field_simp <;> ring

def design : Matrix J J ℝ := Matrix.of fun i j => offset j ^ i.val

theorem samples_eq (hd : 0 < δ) (x : ℝ) :
    samples (basis δ x) (node δ x) = design := by
  ext i j
  simp only [samples, of_apply, basis, node, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hd.ne', design]

/-- Uniform row lower bound by completing three squares. -/
theorem lower (c : J → ℝ) : (1/16) * cost c ≤ cost (designᵀ *ᵥ c) := by
  norm_num [cost, Fin.sum_univ_three, mulVec, dotProduct, design, offset]
  linarith only [sq_nonneg (c 0 + 4/47 * c 1 + 13/47 * c 2),
    sq_nonneg (c 1 + 5/16 * c 2), sq_nonneg (c 2)]

theorem least (hd : 0 < δ) (x : ℝ) :
    IsMinimum (samples (basis δ x) (node δ x))
      (moments (basis δ x) (volume.restrict (ball x δ))) (weight δ) := by
  rw [samples_eq hd, moments_eq hd]
  have hs : design *ᵥ weight δ = ![2*δ,0,2*δ/3] := by
    funext i
    fin_cases i <;> norm_num [design, offset, weight, mulVec, dotProduct, Fin.sum_univ_three] <;>
      ring
  refine ⟨hs, ?_⟩
  intro v hv
  have hi := linearIndependent_row_iff_isUnit.mp (independent_of_lower (by norm_num) lower)
  rw [mulVec_injective_of_isUnit hi (hv.trans hs.symm)]

theorem cubic_remainder (hd : 0 < δ) (x : ℝ) :
    Remainder x δ 1 ((2:ℕ)+1) 1 1 (kernel δ x) (fun y => cubic x - cubic y) (taylor x) := by
  refine ⟨hd, by norm_num, by norm_num, zero_le_one, zero_le_one, ?_, ?_⟩
  · intro y hy hyx
    rw [kernel, abs_of_pos (one_div_pos.mpr hd), Real.rpow_one]
    exact one_div_le_one_div_of_le (dist_pos.mpr hyx) (mem_ball.mp hy).le
  · intro y _
    have h : cubic x - cubic y - taylor x y = -((y-x)^3) := by
      unfold cubic taylor
      ring
    rw [h, abs_neg, abs_pow, Real.dist_eq]
    norm_num

def fit (hd : 0 < δ) (x : ℝ) :
    Fit J volume x δ 1 1 1 2 (kernel δ x) (fun y => cubic x - cubic y)
      (node δ x) (weight δ) where
  tests := basis δ x
  polynomial := taylor x
  coefficients := ![0,-3*x^2,-3*x*δ]
  nodes := inside hd x
  momentsExist i := by
    rw [Real.ball_eq_Ioo]
    exact (show Continuous (basis δ x i) by unfold basis; fun_prop).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  target := (show Continuous (fun y => kernel δ x y * (cubic x - cubic y)) by
    unfold kernel cubic; fun_prop).aestronglyMeasurable
  span y _ := by
    norm_num [kernel, taylor, Fin.sum_univ_three, basis]
    field_simp
    ring
  minimizer := least hd x
  remainder := cubic_remainder hd x

theorem stable (hd : 0 < δ) (x : ℝ) : (fit hd x).Stable 16 := by
  refine ⟨by norm_num, 1/16, by norm_num, ?_, ?_⟩
  · change ∀ c, 1/16 * cost c ≤ cost ((samples (basis δ x) (node δ x))ᵀ *ᵥ c)
    rw [samples_eq hd]
    exact lower
  · simp only [fit, moments_eq hd, Module.finrank_self, Nat.cast_one, Real.rpow_one]
    norm_num [cost, Fin.sum_univ_three, J]
    nlinarith [sq_nonneg δ]

theorem continuum_cubic (hd : 0 < δ) (x : ℝ) :
    continuum volume δ (kernel δ) cubic x = source x := by
  have he : (-(Module.finrank ℝ ℝ : ℝ)-1) = -(2:ℝ) := by norm_num
  rw [continuum, he, Real.rpow_neg hd.le, Real.rpow_two]
  simp only [kernel, integral_const_mul, cubic, Real.ball_eq_Ioo]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le
    (show x-δ ≤ x+δ by linarith), intervalIntegral.integral_sub
      intervalIntegrable_const (by exact (continuous_id.pow 3).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, integral_pow, source]
  norm_num
  field_simp
  ring

open NonlocalKernel.DiscreteComparison

def row (δ : ℝ) : ℝ → J → ℝ := rates δ (kernel δ) (node δ) (fun _ => weight δ)

theorem row_pos (hd : 0 < δ) (x : ℝ) (j : J) : 0 < row δ x j :=
  mul_pos (Real.rpow_pos_of_pos hd _) (mul_pos (weight_pos hd j) (one_div_pos.mpr hd))

/-- The two noncentral contributions written on the physical grid. -/
theorem action (hd : 0 < δ) (v : ℝ → ℝ) (x : ℝ) :
    op (row δ) (node δ) 0 v x =
      (16/15 * (v x - v (x-δ/2)) + 32/45 * (v x - v (x+3*δ/4))) / δ ^ 2 := by
  have he : (-(Module.finrank ℝ ℝ : ℝ)-1) = -(2:ℝ) := by norm_num
  simp only [op, jump, row, rates, kernel, he, Real.rpow_neg hd.le, Real.rpow_two,
    tsum_fintype, Fin.sum_univ_three, Pi.zero_apply, zero_mul, zero_add]
  norm_num [node, offset, weight]
  rw [show x + -(δ * (1/2)) = x - δ/2 by ring, show x + δ*(3/4) = x + 3*δ/4 by ring]
  field_simp

theorem discrete_cubic (hd : 0 < δ) (x : ℝ) :
    op (row δ) (node δ) 0 cubic x = source x - δ/6 := by
  rw [action hd]
  simp only [cubic, source]
  field_simp
  ring

theorem exact_defect (hd : 0 < δ) (x : ℝ) :
    |op (row δ) (node δ) 0 cubic x - continuum volume δ (kernel δ) cubic x| = δ/6 := by
  rw [discrete_cubic hd, continuum_cubic hd, sub_right_comm, sub_self, zero_sub,
    abs_neg, abs_of_pos (by positivity)]

#print axioms stable
#print axioms continuum_cubic
#print axioms exact_defect

end Applications.N5Cubic
