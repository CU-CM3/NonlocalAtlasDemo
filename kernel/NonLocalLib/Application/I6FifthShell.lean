module

public import NonLocalLib.Application.I6FifthKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral shell bounds from first-order interior approximations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base H F} {x : H} {t K : ℝ}

def dyadic (n : ℕ) := (1/2:ℝ)^n

theorem dyadic_mem (n : ℕ) : dyadic n ∈ Ioc (0:ℝ) 1 :=
  ⟨pow_pos (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem dyadic_scale (n : ℕ) : dyadic n ^ 2 * 4^n = 1 := by
  rw [dyadic,← pow_mul,mul_comm n,pow_mul,← mul_pow]
  norm_num

def Approximable (B : Base H F) (x : H) (K : ℝ) :=
  ∀ n, ∃ v : F, ‖x - B.inc v‖^2 ≤ dyadic n * K ∧
    (dyadic n)^2 * ‖v‖^2 ≤ dyadic n * K

theorem tail_squared (ha : Approximable B x K) (n : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, 4^n ≤ B.e i) :
    (∑ i ∈ S, ⟪B.basis i,x⟫^2) ≤ 4 * dyadic n * K := by
  obtain ⟨v,hv,he⟩ := ha n
  have h₀ := (B.at_zero (x-B.inc v)).2 S
  simp only [Real.rpow_zero,one_mul] at h₀
  have h₁ := (B.sob_energy v).2 S
  simp only [Real.rpow_one] at h₁
  have h₂ (i : ℕ) (hi : i ∈ S) : ⟪B.basis i,x⟫^2 ≤
      2 * (⟪B.basis i,x-B.inc v⟫^2 +
        (dyadic n)^2 * (B.e i * ⟪B.basis i,B.inc v⟫^2)) := by
    have ht : 1 ≤ (dyadic n)^2 * B.e i := (dyadic_scale n).symm.le.trans
      (mul_le_mul_of_nonneg_left (hs i hi) (sq_nonneg _))
    have hk := mul_le_mul_of_nonneg_right ht (sq_nonneg ⟪B.basis i,B.inc v⟫)
    rw [inner_sub_right]
    nlinarith only [hk,sq_nonneg (⟪B.basis i,x⟫ - 2*⟪B.basis i,B.inc v⟫)]
  apply (Finset.sum_le_sum h₂).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [h₀.trans hv,(mul_le_mul_of_nonneg_left h₁ (sq_nonneg (dyadic n))).trans he]

def ratio (t : ℝ) := (4:ℝ)^t * (1/2)

theorem ratio_good (ht : t < 1/2) : 0 ≤ ratio t ∧ ratio t < 1 := by
  have he := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 4) ht
  rw [← Real.sqrt_eq_rpow] at he
  rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at he
  exact ⟨by unfold ratio; positivity,by unfold ratio; linarith⟩

theorem shell_bound (ha : Approximable B x K) (ht : 0 < t) (n : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, B.e i ∈ Icc (4^n) (4^(n+1))) :
    (∑ i ∈ S, (B.e i)^t * ⟪B.basis i,x⟫^2) ≤ 4 * (4:ℝ)^t * K * (ratio t)^n := by
  have h₀ := tail_squared ha n S fun i hi => (hs i hi).1
  have hp : 0 ≤ ((4:ℝ)^(n+1))^t := by positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left h₀ hp).trans_eq ?_)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (B.e_pos i).le (hs i hi).2 ht.le) (sq_nonneg _)
  rw [← Real.rpow_natCast_mul (by norm_num),Nat.cast_add,Nat.cast_one,add_mul,one_mul,
    Real.rpow_add (by norm_num),mul_comm (n:ℝ),Real.rpow_mul_natCast (by norm_num),
    dyadic,ratio,mul_pow]
  ring

#print axioms shell_bound

end NonLocalLib.Application.I6.Graded.Fifth
