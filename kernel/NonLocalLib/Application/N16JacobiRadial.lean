module

public import NonLocalLib.Application.N16JacobiBernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collecting the powers after the spherical average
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

def radial (A s : ℝ) (j : ℕ) (z : ℝ) :=
  bernstein j (fun i => Gamma (-s+i) / Gamma (A+i)) z

def multiplier (A s : ℝ) (m : ℕ) :=
  Gamma (-s) * (Gamma (A+s+m)/Gamma (A+s)) / Gamma (A+m)

theorem negative_regular (hs : 0 < s) (hl : s < 1) (i : ℕ) : -s+i ≠ 0 := by
  rcases Nat.eq_zero_or_pos i with hi|hi
  · simp [hi,hs.ne']
  linarith [index_pos hl hi]

theorem radial_eq (hA : 0 < A) (hs : 0 < s) (hl : s < 1) (j : ℕ) (z : ℝ) :
    radial A s j z = row j (fun m => (-z)^m * multiplier A s m) := by
  rw [radial,expand_bernstein]
  refine row_congr fun m _ => ?_
  rw [diff_ratio,vandermonde (negative_regular hs hl) hA,sub_neg_eq_add,
    rise_positive (add_pos hA hs)]
  rfl

theorem choose_eq (hi : i ≤ j) :
    (j.choose i:ℝ) = (Nat.factorial j:ℝ) / (Nat.factorial i * (Nat.factorial (j-i):ℝ)) := by
  rw [eq_div_iff (by positivity),← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi

theorem average_radial (hn : 0 < n) (s : ℝ) (j : ℕ) (z : ℝ) :
    averaged n s j (1-z) z =
      -(Gamma (s+j+1) * Gamma ((n:ℝ)/2)/(Nat.factorial j:ℝ)) * radial ((n:ℝ)/2) s j z := by
  unfold averaged radial bernstein row
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [scale,initial,ratio,choose_eq (Nat.le_of_lt_succ (mem_range.mp hi)),show (i:ℝ)-s = -s+i by ring]
  have h := Gamma_pos_of_pos (show 0 < (n:ℝ)/2+i by positivity)
  field_simp

end NonLocalLib.Application.N16.Jacobi
