module

public import NonLocalLib.Application.N16JacobiVandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial expansions in powers and Bernstein form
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

def bernstein (j : ℕ) (F : ℕ → ℝ) (z : ℝ) :=
  row j (fun i => F i * z^i * (1-z)^(j-i))

def diffSum (j : ℕ) (F : ℕ → ℝ) :=
  row j (fun i => (-1:ℝ)^i * F i)

theorem expand_bernstein (j : ℕ) (F : ℕ → ℝ) (z : ℝ) :
    bernstein j F z = row j (fun m => (-z)^m * diffSum m F) := by
  let G := fun m i => (-z)^m * ((-1:ℝ)^i * F i)
  have h : row j (fun m => (-z)^m * diffSum m F) =
      row j (fun m => row m (G m)) := by
    apply row_congr
    intro m _
    rw [diffSum,← row_mul]
  rw [h,triangle,bernstein]
  apply row_congr
  intro i _
  rw [show 1-z = -z+1 by ring,← row_pow,← row_mul]
  apply row_congr
  intro l _
  unfold G
  rw [pow_add,one_pow]
  have he : (-z)^i * (-1:ℝ)^i = z^i := by rw [← mul_pow];ring_nf
  linear_combination -(F i * (-z)^l)*he

theorem expand_shift (k : ℕ) (F : ℕ → ℝ) (z : ℝ) :
    row k (fun j => F j * (z-1)^j) =
    row k (fun m => z^m * diffSum (k-m) (fun l => F (m+l))) := by
  let G := fun j m => F j * (z^m * (-1:ℝ)^(j-m))
  have h : row k (fun j => F j * (z-1)^j) = row k (fun j => row j (G j)) := by
    apply row_congr
    intro j _
    rw [sub_eq_add_neg,← row_pow,← row_mul]
  rw [h,triangle]
  apply row_congr
  intro i _
  rw [diffSum,← row_mul]
  apply row_congr
  intro l _
  unfold G
  rw [Nat.add_sub_cancel_left]
  ring

theorem diff_ratio (x y : ℝ) (k : ℕ) :
    diffSum k (fun i => Gamma (x+i) / Gamma (y+i)) = alternating x y k := by
  apply row_congr
  intro i _
  ring

end NonLocalLib.Application.N16.Jacobi
