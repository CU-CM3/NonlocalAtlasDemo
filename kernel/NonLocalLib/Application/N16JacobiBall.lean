module

public import NonLocalLib.Application.N16JacobiPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Explicit Jacobi data on the unit ball

The proof evaluates the paired ray integral, takes the angular moments and then changes the finite polynomial basis. It does not pass to the limit in either unpaired half-ray.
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

theorem value_jacobi (hs : 0 < s) (hl : s < 1) (hx : ‖x‖ < 1) (k : ℕ) :
    Value s x (fun y => weight s y * datum s k y) (eigenvalue (finrank ℝ E) k s * datum s k x) := by
  let n := finrank ℝ E
  let z := ‖x‖^2
  let A := (n:ℝ)/2
  let c := normalization n s * (surface n / 2)
  have hn : 0 < n := finrank_pos
  have h (j : ℕ) := (weighted_value hs hl hx j).times (term n s k j)
  have he : row k (fun j => term n s k j * (c*averaged n s j (1-z) z)) =
      eigenvalue n k s * poly A s k z := by
    rw [← multiplied hn hs hl,linearCombination,← row_mul]
    refine row_congr fun j _ => ?_
    exact mul_left_comm _ _ _
  have H := (value_row k h).times (prefactor A s k)
  change Value s x _
    (prefactor A s k * row k (fun j => term n s k j * (c*averaged n s j (1-z) z))) at H
  rw [he,mul_left_comm] at H
  rw [weighted_expansion hs,datum,ite_eq_left hx,jacobi_eq]
  exact H

-- claim: N16-t6-1@1
/-- N16, Theorem 6.1 (arXiv:1610.05558v2, p. 16). For every order
0 < s < 1, every nonnegative integer k and each interior point of
the unit ball in a positive finite dimension, the principal value
in (1.1) for the weighted Jacobi polynomial equals λₖ,ₛ times the
original polynomial datum. The deleted neighborhoods are Euclidean
balls and the integral extends over the exterior as well. -/
theorem jacobi_ball (hs : 0 < s) (hl : s < 1) (k : ℕ) (x : E) (hx : ‖x‖ < 1) :
    Tendsto (fun ε => normalization (finrank ℝ E) s *
        ∫ y in {y : E | ε < ‖x-y‖},
          (weight s x * datum s k x - weight s y * datum s k y) /
            ‖x-y‖^((finrank ℝ E:ℝ)+2*s))
      (𝓝[>] 0) (𝓝 (eigenvalue (finrank ℝ E) k s * datum s k x)) :=
  (value_jacobi hs hl hx k).limit

#print axioms jacobi_ball

end NonLocalLib.Application.N16.Jacobi
