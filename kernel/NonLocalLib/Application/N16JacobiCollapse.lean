module

public import NonLocalLib.Application.N16JacobiReflect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Jacobi combination is an eigenvector of the finite transform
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

def scalar (A s : ℝ) (k : ℕ) :=
  Gamma (-s) * Gamma (A+s+k) * Gamma (s+1+k) /
    (Gamma (A+s) * Gamma (1+k) * Gamma (A+k))

theorem combination_scalar (hA : 0 < A) (hs : 0 < s) (hl : s < 1) (k : ℕ) (z : ℝ) :
    combination A s k z = scalar A s k * poly A s k z := by
  rw [combination_eq hA hs hl,poly_eq,← row_mul]
  apply row_congr
  intro m hm
  have hB : 0 < A+s+k := by positivity
  rw [reflected_eq hB one_pos (add_pos hA hs) (by ring) hm,
    reflected_eq hB (by positivity) hA (by ring) hm,multiplier,scalar]
  have ha := Gamma_pos_of_pos (show 0 < A+k by positivity)
  have hb := Gamma_pos_of_pos (show 0 < s+1+k by positivity)
  have hc := Gamma_pos_of_pos (show 0 < A+s+m by positivity)
  have hd := Gamma_pos_of_pos (show 0 < A+m by positivity)
  have he := Gamma_pos_of_pos (add_pos hA hs)
  have hf := Gamma_pos_of_pos (show (0:ℝ) < 1+k by positivity)
  field_simp

def linearCombination (n : ℕ) (s : ℝ) (k : ℕ) (z : ℝ) :=
  row k (fun j => (-1:ℝ)^j * quotient ((n:ℝ)/2+s+k) (s+1) j * averaged n s j (1-z) z)

theorem linear_eq (hn : 0 < n) (hs : 0 < s) (k : ℕ) (z : ℝ) :
    linearCombination n s k z = -Gamma ((n:ℝ)/2) * combination ((n:ℝ)/2) s k z := by
  rw [linearCombination,combination,← row_mul]
  refine row_congr fun j _ => ?_
  rw [average_radial hn,quotient,quotient,show (1:ℝ)+j = j+1 by ring,Gamma_nat_eq_factorial,
    show s+1+j = s+j+1 by ring]
  have ha := Gamma_pos_of_pos (show 0 < s+j+1 by positivity)
  field_simp

end NonLocalLib.Application.N16.Jacobi
