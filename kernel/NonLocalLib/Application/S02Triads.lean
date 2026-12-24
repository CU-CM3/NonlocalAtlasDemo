module

public import NonLocalLib.Application.S02SpectralMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S02 · Third derivatives on interacting Fourier modes

Place the high weight on a largest input. With the other two
indices fixed, the remaining input and the output determine each
other exactly, so there is no cutoff-dependent factor.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S02.Allen

open MeasureTheory Real Set Filter Topology NonLocalLib.Kernel
open scoped ComplexConjugate RealInnerProductSpace
attribute [local instance] period_pos

def pointCost (a : Coeff) (n : ℤ) := weight n * ‖a n‖^2

def pairCost (a : Coeff) (n i j k : ℤ) :=
  (pointCost a n + pointCost a i) * ‖a j‖ * ‖a k‖

theorem pointCost_nn (a : Coeff) (n : ℤ) : 0 ≤ pointCost a n := by
  unfold pointCost weight
  positivity

theorem pairCost_nn (a : Coeff) (n i j k : ℤ) : 0 ≤ pairCost a n i j k := by
  unfold pairCost pointCost weight
  positivity

theorem control_pair (a : Coeff) (n i j k : ℤ) (h : |(n:ℝ)| ≤ 3*|(i:ℝ)|) :
    weight n * (‖a i‖ * ‖a j‖ * ‖a k‖ * ‖a n‖) ≤ 729 * pairCost a n i j k := by
  have wi : weight n ≤ 729 * weight i := by
    have e := pow_le_pow_left₀ (abs_nonneg _) h 6
    rw [mul_pow, Even.pow_abs (by decide : Even 6), Even.pow_abs (by decide : Even 6)] at e
    unfold weight
    linarith only [e]
  have bd : weight n * (‖a i‖ * ‖a n‖) ≤ 729 * (pointCost a n + pointCost a i) := by
    unfold pointCost
    have hw := weight_pos n
    have d := mul_le_mul_of_nonneg_right wi (sq_nonneg ‖a i‖)
    nlinarith only [d,mul_nonneg hw.le (sq_nonneg (‖a i‖ - ‖a n‖)),
      mul_nonneg hw.le (sq_nonneg ‖a n‖)]
  unfold pairCost
  convert mul_le_mul_of_nonneg_right bd (mul_nonneg (norm_nonneg (a j)) (norm_nonneg (a k)))
    using 1 <;> ring

theorem three_choices (a : Coeff) {n i j k : ℤ} (e : n-k=i-j) :
    weight n * (‖a i‖ * ‖a j‖ * ‖a k‖ * ‖a n‖) ≤
    729 * (pairCost a n i j k + pairCost a n j i k + pairCost a n k i j) := by
  have eq : (n:ℝ) = (i:ℝ)-j+k := by exact_mod_cast (by omega : n=i-j+k)
  have tri : |(n:ℝ)| ≤ |(i:ℝ)| + |(j:ℝ)| + |(k:ℝ)| := by
    rw [eq]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
  have h₁ := pairCost_nn a n i j k
  have h₂ := pairCost_nn a n j i k
  have h₃ := pairCost_nn a n k i j
  by_cases h : |(n:ℝ)| ≤ 3*|(i:ℝ)|
  · linarith only [control_pair a n i j k h,h₂,h₃]
  by_cases g : |(n:ℝ)| ≤ 3*|(j:ℝ)|
  · linarith only [control_pair a n j i k g,h₁,h₃]
  have d : |(n:ℝ)| ≤ 3*|(k:ℝ)| := by linarith only [tri,h,g]
  linarith only [control_pair a n k i j d,h₁,h₂]

variable (s : Finset ℤ) (a : Coeff)

theorem pair_sum (P : ℤ → ℤ → ℤ → ℤ → Prop) [∀ n i j k, Decidable (P n i j k)]
    (f g : ℤ → ℤ → ℤ → ℤ) (left : ∀ n i j k, P n i j k ↔ i=f n j k)
    (right : ∀ n i j k, P n i j k ↔ n=g i j k) :
    (∑ n ∈ s, ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
      if P n i j k then pairCost a n i j k else 0) ≤ 2 * high s a * absSum s a ^ 2 := by
  have cut (c : ℝ) (h : 0 ≤ c) (l : ℤ) : (∑ i ∈ s, if i=l then c else 0) ≤ c := by
    rw [Finset.sum_ite_eq']
    split <;> simp [h]
  have each (j k : ℤ) :
      (∑ n ∈ s, ∑ i ∈ s, if P n i j k then pairCost a n i j k else 0) ≤
      2 * high s a * ‖a j‖ * ‖a k‖ := by
    let A (r : ℤ) := pointCost a r * ‖a j‖ * ‖a k‖
    have pos (r : ℤ) : 0 ≤ A r :=
      mul_nonneg (mul_nonneg (pointCost_nn ..) (norm_nonneg _)) (norm_nonneg _)
    have split (n i : ℤ) :
        (if P n i j k then pairCost a n i j k else 0) =
        (if i=f n j k then A n else 0) + (if n=g i j k then A i else 0) := by
      simp only [← left, ← right]
      unfold pairCost A
      split <;> ring
    simp_rw [split, Finset.sum_add_distrib]
    conv_lhs => rhs; rw [Finset.sum_comm]
    have hh : 2 * high s a * ‖a j‖ * ‖a k‖ = (∑ n ∈ s, A n) + ∑ n ∈ s, A n := by
      unfold A pointCost high
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring
    rw [hh]
    exact add_le_add (Finset.sum_le_sum fun r _ => cut _ (pos r) _)
      (Finset.sum_le_sum fun r _ => cut _ (pos r) _)
  have exchange (F : ℤ → ℤ → ℤ → ℤ → ℝ) :
      (∑ n ∈ s, ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, F n i j k) =
      ∑ j ∈ s, ∑ k ∈ s, ∑ n ∈ s, ∑ i ∈ s, F n i j k := by
    conv_lhs =>
      arg 2; ext n; rw [Finset.sum_comm]
      arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
  rw [exchange]
  apply (Finset.sum_le_sum (s:=s) fun j _ =>
    Finset.sum_le_sum (s:=s) fun k _ => each j k).trans_eq
  simp only [← Finset.mul_sum, ← Finset.sum_mul, absSum, sq, mul_assoc]

def cost1 (n i j k : ℤ) := if n-k=i-j then pairCost a n i j k else 0
def cost2 (n i j k : ℤ) := if n-k=i-j then pairCost a n j i k else 0
def cost3 (n i j k : ℤ) := if n-k=i-j then pairCost a n k i j else 0

theorem per_mode (n : ℤ) :
    -(weight n * (reaction s a n * conj (a n)).re) ≤
    729 * ((∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, cost1 a n i j k) +
      (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, cost2 a n i j k) +
      (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, cost3 a n i j k)) := by
  simp only [reaction,Finset.sum_mul,Complex.re_sum,← Finset.sum_add_distrib,
    Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => ?_
  by_cases h : n-k=i-j
  · simp only [cost1,cost2,cost3,ite_eq_left h]
    apply le_trans _ (three_choices a h)
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (weight_pos _).le
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq (by simp))
  · simp [cost1,cost2,cost3,h]

theorem cubic_high :
    -(∑ n ∈ s, weight n * (reaction s a n * conj (a n)).re) ≤
    4374 * high s a * absSum s a ^ 2 := by
  have h₁ : (∑ n ∈ s, ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, cost1 a n i j k) ≤
      2 * high s a * absSum s a ^ 2 :=
    pair_sum s a (fun n i j k => n-k=i-j) (fun n j k => n-k+j)
      (fun i j k => i-j+k) (by intros; omega) (by intros; omega)
  have h₂ : (∑ n ∈ s, ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, cost2 a n i j k) ≤
      2 * high s a * absSum s a ^ 2 := by
    conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
    exact pair_sum s a (fun n i j k => n-k=j-i) (fun n j k => j-n+k)
      (fun i j k => j-i+k) (by intros; omega) (by intros; omega)
  have h₃ : (∑ n ∈ s, ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, cost3 a n i j k) ≤
      2 * high s a * absSum s a ^ 2 := by
    conv_lhs =>
      arg 2; ext n
      arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
    exact pair_sum s a (fun n i j k => n-i=j-k) (fun n j k => n-j+k)
      (fun i j k => j-k+i) (by intros; omega) (by intros; omega)
  rw [← Finset.sum_neg_distrib]
  apply (Finset.sum_le_sum (fun n _ => per_mode s a n)).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith only [h₁,h₂,h₃]

#print axioms cubic_high

end NonLocalLib.Application.S02.Allen
