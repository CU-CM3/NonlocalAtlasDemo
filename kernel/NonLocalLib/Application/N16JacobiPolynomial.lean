module

public import NonLocalLib.Application.N16JacobiLinearity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The polynomial as printed in N16 and its exterior cutoff
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel Module

variable {s t a b c d w p q r R δ ε : ℝ} {i j k m n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {x y z u v : E}

local notation "S" => sphere (0 : E) 1
local notation "σ" => Measure.toSphere (volume : Measure E)
variable {f g : E → ℝ} {h : E}
open Finset

/-- Jacobi polynomial with the normalization in the display preceding
Theorem 6.1 of N16. Here a and b stand for α and β respectively. -/
def jacobi (a b : ℝ) (k : ℕ) (r : ℝ) :=
  Gamma (a+k+1) / ((k.factorial:ℝ) * Gamma (a+b+k+1)) *
    row k (fun j => Gamma (a+b+k+j+1)/Gamma (a+j+1) * ((r-1)/2)^j)

def prefactor (A s : ℝ) (k : ℕ) :=
  Gamma (s+k+1) / ((k.factorial:ℝ) * Gamma (A+s+k))

theorem jacobi_eq (A s : ℝ) (k : ℕ) (z : ℝ) :
    jacobi s (A-1) k (2*z-1) = prefactor A s k * poly A s k z := by
  rw [jacobi,prefactor,poly,show s+(A-1)+k+1 = A+s+k by ring]
  congr 1
  apply row_congr
  intro i _
  rw [quotient,show s+(A-1)+k+i+1 = A+s+k+i by ring,show s+i+1 = s+1+i by ring,
    show (2*z-1-1)/2 = z-1 by ring]

def datum (s : ℝ) (k : ℕ) (x : E) :=
  if ‖x‖ < 1 then jacobi s ((finrank ℝ E:ℝ)/2-1) k (2*‖x‖^2-1) else 0

def term (n : ℕ) (s : ℝ) (k j : ℕ) :=
  (-1:ℝ)^j * quotient ((n:ℝ)/2+s+k) (s+1) j

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem weighted_expansion (hs : 0 < s) (k : ℕ) :
    (fun y : E => weight s y * datum s k y) = fun y =>
      prefactor ((finrank ℝ E:ℝ)/2) s k *
        row k (fun j => term (finrank ℝ E) s k j * weight (s+j) y) := by
  funext y
  by_cases hy : ‖y‖ < 1
  · rw [datum,ite_eq_left hy,jacobi_eq,mul_left_comm,poly,← row_mul]
    congr 1
    refine row_congr fun j _ => ?_
    have hp : 0 < 1-‖y‖^2 := by nlinarith [norm_nonneg y]
    rw [term,weight,weight,max_eq_left hp.le,Real.rpow_add_natCast hp.ne',
      show ‖y‖^2-1 = (-1:ℝ)*(1-‖y‖^2) by ring,mul_pow]
    ring
  have ht : 1-‖y‖^2 ≤ 0 := by nlinarith [le_of_not_gt hy]
  have hz (j : ℕ) : weight (s+j) y = 0 := posPow_zero (by positivity) ht
  simp only [datum,ite_eq_right hy,mul_zero,row,hz,Finset.sum_const_zero]

end NonLocalLib.Application.N16.Jacobi
