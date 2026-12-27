module

public import NonLocalLib.Application.I6GradedFully
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A spectral energy with bounded weights
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Base
variable (B : Base H F)


def capped (S : Finset ℕ) (M : ℝ) (x : H) :=
  ∑ i ∈ S, min (B.e i) M * (B.coeff x i)^2

def remainderSq (S : Finset ℕ) (x : H) :=
  ‖x‖^2 - ∑ i ∈ S, (B.coeff x i)^2

def cutoff (M : ℝ) (x : H) (i : ℕ) := if B.e i ≤ M then B.coeff x i else 0

theorem remainder_limit (x : H) :
    Tendsto (fun S => B.remainderSq S x) atTop (𝓝 0) := by
  have ht : Tendsto (fun S : Finset ℕ => ∑ i ∈ S, (B.coeff x i)^2) atTop (𝓝 (‖x‖^2)) :=
    B.square_sum x
  rw [← sub_self (‖x‖^2)]
  exact (tendsto_const_nhds (x:=‖x‖^2)).sub ht

theorem capped_mono {S T : Finset ℕ} (hst : S ⊆ T) {M : ℝ} (hm : 0 ≤ M) (x : H) :
    B.capped S M x ≤ B.capped T M x :=
  Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ =>
    mul_nonneg (le_min (B.e_pos i).le hm) (sq_nonneg _)

theorem capped_approximation (S : Finset ℕ) (M : ℝ) (x : H) :
    let v := B.series S (B.cutoff M x)
    ‖v‖^2 + M*‖x-B.inc v‖^2 = B.capped S M x + M * B.remainderSq S x := by
  let a := B.cutoff M x
  have split : (∑ i ∈ S, B.e i * (a i)^2) +
      M * ((∑ i ∈ S, (B.coeff x i)^2) - 2 * (∑ i ∈ S, a i * B.coeff x i) +
        ∑ i ∈ S, (a i)^2) = B.capped S M x := by
    rw [capped,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold a cutoff
    split
    next h => rw [min_eq_left h]; ring
    next h => rw [min_eq_right (le_of_not_ge h)]; ring
  change ‖B.series S a‖^2 + M*‖x - B.inc (B.series S a)‖^2 = _
  rw [B.norm_series,B.image_series,norm_sub_sq_real,B.norm_load,B.load_inner,
    ← split,remainderSq]
  unfold coeff
  ring

theorem capped_lower {M : ℝ} (hm : 0 ≤ M) (S : Finset ℕ) (x : H) (v : F) :
    B.capped S M x ≤ 2*(‖v‖^2 + M*‖x-B.inc v‖^2) := by
  have h₁ := (B.sob_energy v).2 S
  have h₂ := (B.at_zero (x-B.inc v)).2 S
  simp only [Real.rpow_one] at h₁
  simp only [Real.rpow_zero,one_mul] at h₂
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hm)) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [inner_sub_right]
  have hc := le_min (B.e_pos i).le hm
  have he : ⟪B.basis i,x⟫^2 ≤
      2*(⟪B.basis i,B.inc v⟫^2 + (⟪B.basis i,x⟫ - ⟪B.basis i,B.inc v⟫)^2) := by
    nlinarith only [sq_nonneg (⟪B.basis i,x⟫-2*⟪B.basis i,B.inc v⟫)]
  apply (mul_le_mul_of_nonneg_left he hc).trans
  rw [mul_left_comm, mul_add (min _ _)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) (by norm_num)

end Base

end NonLocalLib.Application.I6.Graded
