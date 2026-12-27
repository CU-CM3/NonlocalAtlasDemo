module

public import NonLocalLib.Application.N16JacobiRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expansion at the opposite endpoint of the Jacobi interval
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

def quotient (B y : ℝ) (j : ℕ) := Gamma (B+j)/Gamma (y+j)

def reflected (B y : ℝ) (k m : ℕ) :=
  diffSum (k-m) (fun l => quotient B y (m+l))

theorem reflected_eq (hB : 0 < B) (hy : 0 < y) (hA : 0 < A)
    (he : B+1 = y+A+k) (hm : m ≤ k) :
    reflected B y k m =
      Gamma (B+m) * ((-1:ℝ)^(k-m)*Gamma (A+k)/Gamma (A+m)) / Gamma (y+k) := by
  have hi : ∀ i : ℕ, B+m+i ≠ 0 := fun _ => ne_of_gt (by positivity)
  have hh : (y+m)-(B+m) = 1-((A+m)+((k-m:ℕ):ℝ)) := by rw [Nat.cast_sub hm];linarith
  have hf : reflected B y k m = alternating (B+m) (y+m) (k-m) := by
    unfold reflected diffSum quotient alternating
    apply row_congr
    intro i _
    dsimp only
    rw [Nat.cast_add,← add_assoc,← add_assoc]
    ring
  rw [hf,vandermonde hi (by positivity),hh,rise_reverse (by positivity),Nat.cast_sub hm,
    show A+m+((k:ℝ)-m) = A+k by ring,show y+m+((k:ℝ)-m) = y+k by ring]

def poly (A s : ℝ) (k : ℕ) (z : ℝ) :=
  row k (fun j => quotient (A+s+k) (s+1) j * (z-1)^j)

def combination (A s : ℝ) (k : ℕ) (z : ℝ) :=
  row k (fun j => (-1:ℝ)^j * quotient (A+s+k) 1 j * radial A s j z)

theorem poly_eq (A s : ℝ) (k : ℕ) (z : ℝ) :
    poly A s k z = row k (fun m => z^m * reflected (A+s+k) (s+1) k m) :=
  expand_shift _ _ _

theorem combination_eq (hA : 0 < A) (hs : 0 < s) (hl : s < 1) (k : ℕ) (z : ℝ) :
    combination A s k z =
      row k (fun m => z^m * multiplier A s m * reflected (A+s+k) 1 k m) := by
  let G := fun j m => (-1:ℝ)^j * quotient (A+s+k) 1 j * ((-z)^m * multiplier A s m)
  have he : combination A s k z = row k (fun j => row j (G j)) := by
    apply row_congr
    intro j _
    rw [radial_eq hA hs hl,← row_mul]
  rw [he,triangle]
  apply row_congr
  intro m _
  rw [reflected,diffSum,← row_mul]
  apply row_congr
  intro l _
  unfold G
  rw [pow_add]
  have h : (-1:ℝ)^m*(-z)^m = z^m := by rw [← mul_pow];ring_nf
  linear_combination ((-1:ℝ)^l * quotient (A+s+k) 1 (m+l) * multiplier A s m)*h

end NonLocalLib.Application.N16.Jacobi
