module

public import NonLocalLib.Application.N16JacobiCoefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact chord formula for every integer increment
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}
variable {A B M C H L : ℝ} {F D : ℝ → ℝ}
variable {U V D₀ ρ : ℝ}

theorem term_deriv (hs : 0 < s) (hi : i ≤ j) (t b : ℝ) :
    HasDerivAt (fun x => lineTerm s (j+1) i x b) ((s+j+1)*lineTerm s j i t b) t := by
  convert (hasDerivAt_pow (j+1-i) t).const_mul
    (scale s (j+1) i * initial s i * b^(2*i)) using 1
  · rfl
  rw [show j+1-i-1 = j-i by omega,lineTerm,show ((j+1-i:ℕ):ℝ) = ((j-i:ℕ):ℝ)+1 by
    rw [show j+1-i = (j-i)+1 by omega,Nat.cast_succ]]
  linear_combination -(initial s i * b^(2*i) * t^(j-i)) * scale_succ hs hi

theorem poly_deriv (hs : 0 < s) (j : ℕ) (t b : ℝ) :
    HasDerivAt (fun x => linePoly s (j+1) x b) ((s+j+1)*linePoly s j t b) t := by
  have h := HasDerivAt.fun_sum (u:=Finset.range (j+1))
    (A:=fun i x => lineTerm s (j+1) i x b)
    (A':=fun i => (s+j+1)*lineTerm s j i t b)
    (fun i hi => term_deriv hs (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) t b)
  rw [← Finset.mul_sum] at h
  have he : ∀ x, linePoly s (j+1) x b =
      (∑ i ∈ Finset.range (j+1), lineTerm s (j+1) i x b) + lineTerm s (j+1) (j+1) 0 b := by
    intro x
    rw [linePoly,Finset.sum_range_succ]
    simp only [lineTerm,Nat.sub_self,pow_zero]
  simp_rw [he]
  exact h.add_const _

theorem chord_formula (hs : 0 < s) (hl : s < 1) (ht : 0 < t) (b : ℝ) (j : ℕ) :
    total s (s+j) t b = linePoly s j t b := by
  induction j generalizing t with
  | zero => simpa only [Nat.cast_zero,add_zero,line_zero hs] using total_zero hs hl ht b
  | succ j ih =>
    have he := line_endpoint hs hl (Nat.succ_pos j) b
    rw [Nat.cast_succ,← add_assoc] at he ⊢
    apply same_deriv (F:=fun x => total s (s+j+1) x b)
      (G:=fun x => linePoly s (j+1) x b) ht.le (total_cont hs hl b 0 t j)
      (fun x _ => (poly_deriv hs j x b).continuousAt.continuousWithinAt) _ he.symm
    intro x hx
    refine ⟨_,total_deriv hs hl (by positivity) hx.1 b,?_⟩
    rw [ih hx.1]
    exact poly_deriv hs j x b

#print axioms chord_formula

end NonLocalLib.Application.N16.Jacobi
