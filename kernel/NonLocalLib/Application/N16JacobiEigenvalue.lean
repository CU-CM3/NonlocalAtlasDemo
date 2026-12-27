module

public import NonLocalLib.Application.N16JacobiCollapse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancellation of the surface area and normalization factors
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

def surface (n : ℕ) := (n:ℝ) * (√π ^ n / Gamma ((n:ℝ)/2+1))

theorem surface_half (hn : 0 < n) : surface n / 2 = π^((n:ℝ)/2)/Gamma ((n:ℝ)/2) := by
  have hp : 0 < (n:ℝ)/2 := by positivity
  have he : √π ^ n = π^((n:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  rw [surface,he,Gamma_add_one hp.ne']
  have hg := Gamma_pos_of_pos hp
  field_simp

theorem scalar_value (hn : 0 < n) (hs : 0 < s) (hl : s < 1) (k : ℕ) :
    normalization n s * (surface n / 2) * -Gamma ((n:ℝ)/2) * scalar ((n:ℝ)/2) s k =
      eigenvalue n k s := by
  have he : Gamma (1-s) = -s * Gamma (-s) := by
    rw [show 1-s = -s+1 by ring,Gamma_add_one (neg_ne_zero.mpr hs.ne')]
  have hg : Gamma (-s) ≠ 0 := by
    intro h
    have hz := Gamma_pos_of_pos (sub_pos.mpr hl)
    rw [he,h,mul_zero] at hz
    exact lt_irrefl _ hz
  have hA := Gamma_pos_of_pos (show 0 < (n:ℝ)/2 by positivity)
  have hB := Gamma_pos_of_pos (show 0 < (n:ℝ)/2+s by positivity)
  have hC := Gamma_pos_of_pos (show 0 < (n:ℝ)/2+k by positivity)
  have hP := Real.rpow_pos_of_pos Real.pi_pos ((n:ℝ)/2)
  rw [surface_half hn,normalization,scalar,eigenvalue,he,
    show (1:ℝ)+k = k+1 by ring,Gamma_nat_eq_factorial,add_comm s 1,
    add_comm s ((n:ℝ)/2)]
  field_simp

theorem multiplied (hn : 0 < n) (hs : 0 < s) (hl : s < 1) (k : ℕ) (z : ℝ) :
    normalization n s * (surface n / 2) * linearCombination n s k z =
      eigenvalue n k s * poly ((n:ℝ)/2) s k z := by
  rw [linear_eq hn hs,combination_scalar (by positivity) hs hl,← mul_assoc,← mul_assoc,
    scalar_value hn hs hl]

end NonLocalLib.Application.N16.Jacobi
