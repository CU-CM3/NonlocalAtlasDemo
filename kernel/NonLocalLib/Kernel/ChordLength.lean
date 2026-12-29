module
public import NonLocalLib.Kernel.Unclip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing a chord length without a prescribed rate of convergence
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}

/-- Take just enough short bonds to dominate the square root of the
displacement error. The total length still tends to zero. -/
theorem choose_length {δ R : ℕ → ℝ} (hd : ∀ n, 0 < δ n)
    (ht : Tendsto δ atTop (𝓝 0)) (hr : ∀ n, 0 ≤ R n) (hl : Tendsto R atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, (∀ n, 0 < m n) ∧
      Tendsto (fun n => (m n:ℝ)*δ n) atTop (𝓝 0) ∧
      Tendsto (fun n => R n / ((m n:ℝ)*δ n)) atTop (𝓝 0) := by
  let m := fun n => ⌊√(R n)/δ n⌋₊ + 1
  have hm (n) : 0 < m n := Nat.succ_pos _
  have hu (n) : 0 < (m n:ℝ) * δ n := mul_pos (by exact_mod_cast hm n) (hd n)
  have h₁ (n) : √(R n) ≤ (m n:ℝ) * δ n := by
    rw [← div_le_iff₀ (hd n)]
    simpa [m] using (Nat.lt_floor_add_one (√(R n)/δ n)).le
  have h₂ (n) : (m n:ℝ) * δ n ≤ √(R n) + δ n := by
    have hx := (le_div_iff₀ (hd n)).mp
      (Nat.floor_le (div_nonneg (Real.sqrt_nonneg (R n)) (hd n).le))
    simp only [m,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add_left hx _
  have h₃ := hl.sqrt
  rw [Real.sqrt_zero] at h₃
  have h₄ := h₃.add ht
  rw [add_zero] at h₄
  refine ⟨m,hm,squeeze_zero (fun n => (hu n).le) h₂ h₄,
    squeeze_zero (fun n => div_nonneg (hr n) (hu n).le) (fun n => ?_) h₃⟩
  rw [div_le_iff₀ (hu n)]
  exact (Real.mul_self_sqrt (hr n)).symm.trans_le
    (mul_le_mul_of_nonneg_left (h₁ n) (Real.sqrt_nonneg _))

#print axioms choose_length

end NonLocalLib.Kernel.BondPassage
