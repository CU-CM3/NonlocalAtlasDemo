module

public import NonLocalLib.Application.N19SpatialLayer
public import NonLocalLib.Application.N19Distribution
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform exponential envelope for high vertical coordinates.
Only the lower spectral gap is used. -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ℕ ℝ H}

open NonLocalLib.Kernel.Extension Real

variable {s y k m : ℝ}

lemma scaled {t : ℝ} (ht : 0 < t) (s : ℝ) (gap : k^2 ≤ m) (y : ℝ) :
    2 * kernel s (m*y^2/4) (2*t) ≤
      (2^s * exp (-k*y/2)) * kernel s (m*(y/2)^2 /4) t := by
  have he : -(2*t) + -(m*y^2/4)/(2*t) ≤ -k*y/2 + (-t + -(m*(y/2)^2 /4)/t) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right gap (sq_nonneg y),
      sq_nonneg (4*t-k*y)]
  have h := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
    (show 0 ≤ 2^s * t^(s-1) by positivity)
  rw [exp_add,exp_add,exp_add] at h
  unfold kernel weight
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le,Real.rpow_sub_one (by norm_num)]
  convert h using 1 <;> ring

lemma fast (hs : 0 < s) (gap : k^2 ≤ m) (y : ℝ) :
    mode s m y ≤ (2^s * exp (-k*y/2)) * mode s m (y/2) := by
  have hm : 0 ≤ m := (sq_nonneg _).trans gap
  let g := kernel s (m*y^2/4)
  have ok : IntegrableOn (fun t => g (2*t)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff g _ (by norm_num : (0:ℝ) < 2),mul_zero]
    exact kernel_integrable hs (by positivity)
  have comp := integral_comp_mul_left_Ioi' g 0 (by norm_num : (0:ℝ) < 2)
  rw [mul_zero,smul_eq_mul,← integral_const_mul] at comp
  unfold mode profile
  rw [← mul_div_assoc,← comp,← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (Gamma_pos_of_pos hs).le
  apply integral_mono_ae (ok.const_mul _)
    ((kernel_integrable hs (show 0 ≤ m*(y/2)^2/4 by positivity)).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact scaled ht s gap y

def highConstant (s : ℝ) :=
  2^s * (4^(1-s)/Gamma s) * (1/2:ℝ)^(2*s-2) + |2*s-1| * constant s * 2^(1-s)

lemma envelope (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (gap : k^2 ≤ m) (hy : 0 < y) :
    |deriv (deriv (mode s m)) y| ≤
      highConstant s * m^s * y^(2*s-2) * exp (-k*y/2) := by
  have ht := constant_pos hs
  have q := (mode_range (complement hs).1 hm y).1
  have a := fast hs.1 gap y
  have j := (fast (complement hs).1 gap y).trans (mul_le_of_le_one_right
    (by positivity) (mode_range (complement hs).1 hm _).2)
  have g := (mul_le_mul_of_nonneg_left a hm.le)
  rw [mul_left_comm m] at g
  have lo := g.trans (mul_le_mul_of_nonneg_left
    (mode_decay hs hm (by positivity : 0 < y/2)) (by positivity))
  have m0 := (mode_range hs.1 hm y).1
  rw [second_formula hs hm hy]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg hm.le m0),abs_mul,abs_mul,boundary,
    abs_of_nonneg (mul_nonneg (by positivity) q),abs_of_nonneg (Real.rpow_nonneg hy.le _)]
  have h := mul_le_mul_of_nonneg_left j
    (show 0 ≤ constant s * m^s by positivity)
  apply (add_le_add lo (mul_le_mul_of_nonneg_left h (by positivity))).trans_eq
  unfold highConstant
  rw [show y/2 = y*(1/2) by ring,Real.mul_rpow hy.le (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

end NonLocalLib.Application.N19.Spectral
