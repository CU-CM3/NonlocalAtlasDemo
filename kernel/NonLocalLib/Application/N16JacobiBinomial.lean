module

public import NonLocalLib.Application.N16JacobiPrincipal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two finite changes of order for binomial coefficients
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
open Finset
variable {A B : ℝ} {F G : ℕ → ℝ}

def row (n : ℕ) (F : ℕ → ℝ) := ∑ i ∈ range (n+1), (n.choose i:ℝ) * F i

theorem row_congr (h : ∀ i, i ≤ n → F i = G i) : row n F = row n G :=
  sum_congr rfl fun i hi => congrArg ((n.choose i:ℝ) * ·) (h i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem row_mul (n : ℕ) (F : ℕ → ℝ) (a : ℝ) : row n (fun i => a*F i) = a*row n F := by
  simp only [row,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem row_pow (n : ℕ) (x y : ℝ) :
    row n (fun i => x^i*y^(n-i)) = (x+y)^n := by
  rw [row,add_pow]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem row_next (n : ℕ) (F : ℕ → ℝ) :
    row (n+1) F = row n (fun i => F i + F (i+1)) := by
  unfold row
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,Nat.choose_zero_right,Nat.cast_one,one_mul,
    _root_.add_mul,_root_.mul_add,sum_add_distrib]
  rw [sum_range_succ (fun i => (n.choose (i+1):ℝ) * F (i+1)) n]
  simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),Nat.cast_zero,zero_mul,add_zero]
  rw [sum_range_succ' (fun i => (n.choose i:ℝ) * F i) n]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
  ring

theorem triangle (n : ℕ) (F : ℕ → ℕ → ℝ) :
    row n (fun j => row j (F j)) = row n (fun i => row (n-i) (fun l => F (i+l) i)) := by
  let g := fun i l => (n.choose i:ℝ) * (((n-i).choose l:ℝ) * F (i+l) i)
  refine Eq.trans ?_ ((sum_range_diag_flip (n+1) g).trans ?_)
  · unfold row
    refine sum_congr rfl fun j hj => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold g
    rw [Nat.add_sub_of_le h,← mul_assoc,← Nat.cast_mul,Nat.choose_mul h,Nat.cast_mul,mul_assoc]
  unfold row
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [show n+1-i = (n-i)+1 by omega,mul_sum]

end NonLocalLib.Application.N16.Jacobi
