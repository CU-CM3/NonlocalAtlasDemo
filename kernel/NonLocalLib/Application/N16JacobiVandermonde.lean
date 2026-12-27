module

public import NonLocalLib.Application.N16JacobiBinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite Vandermonde identity for real gamma ratios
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

def rise (x : ℝ) (n : ℕ) := ∏ i ∈ range n, (x + i)

def alternating (x y : ℝ) (n : ℕ) :=
  row n (fun i => (-1:ℝ)^i * Gamma (x+i) / Gamma (y+i))

theorem rise_next (x : ℝ) (n : ℕ) :
    rise x (n+1) = x * rise (x+1) n := by
  rw [rise,rise,prod_range_succ']
  simp only [Nat.cast_succ,Nat.cast_zero,add_zero]
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun _ _ => by ring

theorem gamma_difference (hx : x ≠ 0) (hy : 0 < y) (i : ℕ) :
    (-1:ℝ)^i * Gamma x / Gamma y + (-1:ℝ)^(i+1)*Gamma (x+1) / Gamma (y+1) =
      (y-x) * ((-1:ℝ)^i * Gamma x / Gamma (y+1)) := by
  rw [Gamma_add_one hx,Gamma_add_one hy.ne',pow_succ]
  have h := Gamma_pos_of_pos hy
  field_simp
  ring

theorem vandermonde (hx : ∀ i : ℕ, x+i ≠ 0) (hy : 0 < y) (n : ℕ) :
    alternating x y n = Gamma x * rise (y-x) n / Gamma (y+n) := by
  induction n generalizing y with
  | zero => simp [alternating,row,rise]
  | succ n ih =>
    have he : alternating x y (n+1) = (y-x)*alternating x (y+1) n := by
      unfold alternating
      rw [row_next,← row_mul]
      apply row_congr
      intro i _
      rw [Nat.cast_succ,← add_assoc x,← add_assoc y,show y+1+i = y+(i:ℝ)+1 by ring]
      simpa only [add_sub_add_right_eq_sub] using gamma_difference (hx i)
        (show 0 < y+i by positivity) i
    rw [he,ih (by positivity),rise_next,Nat.cast_succ,show y+1+n = y+((n:ℝ)+1) by ring,
      show y+1-x = y-x+1 by ring]
    ring

theorem rise_positive (hx : 0 < x) (n : ℕ) : rise x n = Gamma (x+n)/Gamma x := by
  induction n with
  | zero => simp [rise,(Gamma_pos_of_pos hx).ne']
  | succ n ih =>
    rw [rise,prod_range_succ,← rise,ih,Nat.cast_succ,← add_assoc,
      Gamma_add_one (show x+(n:ℝ) ≠ 0 by positivity)]
    ring

theorem rise_reverse (hx : 0 < x) (n : ℕ) :
    rise (1-(x+n)) n = (-1:ℝ)^n * Gamma (x+n)/Gamma x := by
  induction n with
  | zero => simp [rise,(Gamma_pos_of_pos hx).ne']
  | succ n ih =>
    rw [rise_next,Nat.cast_succ,show 1-(x+((n:ℝ)+1))+1 = 1-(x+n) by ring,ih,
      ← add_assoc x,Gamma_add_one (show x+(n:ℝ) ≠ 0 by positivity),pow_succ]
    ring

end NonLocalLib.Application.N16.Jacobi
