module

public import NonLocalLib.Kernel.WindowEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The two terminal currents determine the common level
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Window

open scoped Classical

variable {ι : Type*} [Fintype ι] (a b : ι → ℝ)

theorem common {v : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (he : (∑ i, (b i * (1-v i) - a i * v i)) = 0)
    {m r : ℝ} (hclose : ∀ i, |v i-m| ≤ r) :
    |((∑ i, a i) + (∑ i, b i))*m - ∑ i, b i| ≤ ((∑ i, a i) + (∑ i, b i))*r := by
  have hid : (∑ i, (a i+b i)*(m-v i)) =
      ((∑ i, a i) + (∑ i, b i))*m - ∑ i, b i := by
    calc
      _ = ∑ i, ((a i+b i)*m - b i + (b i * (1-v i) - a i * v i)) := by
        apply Finset.sum_congr rfl
        intros
        ring
      _ = _ := by rw [Finset.sum_add_distrib,he,add_zero,Finset.sum_sub_distrib,
          ← Finset.sum_mul,Finset.sum_add_distrib]
  rw [← hid,← Finset.sum_add_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hn := add_nonneg (ha i) (hb i)
  rw [abs_mul,abs_of_nonneg hn,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (hclose i) hn

theorem center {A B m r e : ℝ} (hp : 0 < A+B) (hd : |A-B| ≤ (A+B)*e)
    (he : |(A+B)*m-B| ≤ (A+B)*r) :
    |m-1/2| ≤ r+e := by
  have hn := le_trans (abs_nonneg _) hd
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp]
  rw [abs_le] at hd he ⊢
  constructor <;> linarith

end NonLocalLib.Kernel.Window
