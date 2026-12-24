module

public import NonLocalLib.Kernel.FourierWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted absolute convergence is preserved by discrete convolution

All products are unrestricted sums over integer frequencies. The
change of variables is a bijection of the integer lattice.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FourierWeight

def mix (a b : ℤ → ℂ) (n : ℤ) := ∑' i, a i * b (n-i)

def shear : ℤ × ℤ ≃ ℤ × ℤ where
  toFun z := (z.2,z.1-z.2)
  invFun z := (z.1+z.2,z.1)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem weight_add (i j : ℤ) : weight (i+j) ≤ 2 * weight i * weight j := by
  have hi := one i
  have hj := one j
  have hp := le_mul_of_one_le_right (pos i).le hj
  have hq := le_mul_of_one_le_left (pos j).le hi
  have h1 : |(i:ℝ)| ≤ weight i := le_max_right _ _
  have h2 : |(j:ℝ)| ≤ weight j := le_max_right _ _
  rw [weight,Int.cast_add]
  refine max_le ?_ ?_
  · linarith only [hi,hp]
  · linarith only [abs_add_le (i:ℝ) (j:ℝ),h1,h2,hp,hq]

variable {a b : ℤ → ℂ} {k : ℕ}

theorem Absolute.mixed (ha : Absolute k a) (hb : Absolute k b) :
    Absolute k (mix a b) := by
  let M (z : ℤ × ℤ) := weight z.1^k * ‖a z.2 * b (z.1-z.2)‖
  have hM : Summable M := by
    have h := (Summable.mul_of_nonneg ha hb
      (fun i => mul_nonneg (pow_nonneg (pos i).le _) (norm_nonneg _))
      (fun j => mul_nonneg (pow_nonneg (pos j).le _) (norm_nonneg _))).mul_left ((2:ℝ)^k)
    apply Summable.of_nonneg_of_le
      (fun z => mul_nonneg (pow_nonneg (pos z.1).le _) (norm_nonneg _)) _
      (h.comp_injective shear.injective)
    rintro ⟨n,i⟩
    have hh := weight_add i (n-i)
    rw [add_sub_cancel] at hh
    change weight n ^ k * ‖a i * b (n-i)‖ ≤
      2^k * (weight i^k * ‖a i‖ * (weight (n-i)^k * ‖b (n-i)‖))
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pos n).le hh k) (norm_nonneg _)).trans_eq
    rw [norm_mul,mul_pow,mul_pow]
    ring
  have plain : Summable (fun z : ℤ × ℤ => ‖a z.2 * b (z.1-z.2)‖) :=
    (ha.norm.mul_norm hb.norm).comp_injective shear.injective
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (pos n).le _) (norm_nonneg _)) ?_ hM.prod
  intro n
  change weight n^k * ‖∑' i, a i * b (n-i)‖ ≤
    ∑' i, weight n^k * ‖a i * b (n-i)‖
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (plain.prod_factor n))
    (pow_nonneg (pos n).le _)

theorem polynomial_iteration {G : (ℤ → ℂ) → ℤ → ℂ}
    (initial : Absolute 0 a)
    (stable : ∀ k : ℕ, Absolute k a → Absolute k (G a))
    (gain : ∃ B : ℝ, ∀ n : ℤ, n ≠ 0 → weight n * ‖a n‖ ≤ B * ‖G a n‖) :
    ∀ k : ℕ, Absolute k a := by
  obtain ⟨_,bound⟩ := gain
  intro k
  induction k with
  | zero => exact initial
  | succ k ih => exact (stable k ih).succ bound

end NonLocalLib.Kernel.FourierWeight
