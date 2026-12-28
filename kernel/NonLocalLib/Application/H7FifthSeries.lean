module

public import NonLocalLib.Application.H7FifthTails
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · A finite analytic expansion of the actual L1 symbol
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue (b)
variable {j k m n : ℕ}
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application.H9Continue
variable {K d θ δ R : ℝ} {q : ℂ}

def rowCoeff (α τ : ℝ) : ℕ → ℂ
  | 0 => cellCoeff α τ 0
  | j+1 => cellCoeff α τ (j+1) - cellCoeff α τ j

def l1Symbol (α τ : ℝ) (q : ℂ) := transform α τ 0 (reciprocalClock q)

def symbolRemainder (α τ : ℝ) (j : ℕ) (q : ℂ) :=
  coeffTail α τ (j+1) q - coeffTail α τ j q

theorem first_cell (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ) (hq : q ∈ disc) :
    l1Symbol α τ q = rowCoeff α τ 0 + q*symbolRemainder α τ 0 q := by
  have hh : l1Symbol α τ q = (1-q)*coeffTail α τ 0 q := by
    rw [coeffTail,reciprocalClock,← mul_assoc,mul_inv_cancel₀ (disc_ne_one hq),one_mul]
    rfl
  rw [hh,rowCoeff,symbolRemainder]
  linear_combination tail_step ha ha' ht hq 0

theorem next_cell (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ) (hq : q ∈ disc) (j : ℕ) :
    symbolRemainder α τ j q =
      rowCoeff α τ (j+1) + q*symbolRemainder α τ (j+1) q := by
  rw [symbolRemainder,symbolRemainder,rowCoeff]
  linear_combination tail_step ha ha' ht hq (j+1) - tail_step ha ha' ht hq j

-- claim: H7-t4-1@1
/-- At every finite order, the sampled transform has the L1 difference
coefficients as its exact analytic jet. No convergence of a formal series is assumed. -/
theorem symbol_expansion (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ) (n : ℕ) :
    Expansion n (l1Symbol α τ) (rowCoeff α τ) := by
  refine ⟨symbolRemainder α τ n,(tail_diff ha ha' ht (n+1)).sub (tail_diff ha ha' ht n),?_⟩
  intro q hq
  induction n with
  | zero => simpa [prefixSum,smul_eq_mul] using first_cell ha ha' ht hq
  | succ n ih =>
    rw [ih,next_cell ha ha' ht hq n,prefixSum,prefixSum,Finset.sum_range_succ _ (n+1)]
    simp only [smul_eq_mul,pow_succ]
    ring

#print axioms symbol_expansion

end NonLocalLib.Application.H7.Fifth
