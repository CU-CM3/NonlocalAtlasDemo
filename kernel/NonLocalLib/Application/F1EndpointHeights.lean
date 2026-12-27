module

public import NonLocalLib.Application.F1EndpointBands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A power inequality for any finite collection of adjacent levels
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {u : ℕ → ℝ}
open Finset

theorem sum_powers {v : ℕ → ℝ} (hv : ∀ j, 0 ≤ v j) (hp : 1 ≤ p) (n : ℕ) :
    ∑ j ∈ range n, (v j)^p ≤ (∑ j ∈ range n, v j)^p := by
  induction n with
  | zero => simp [Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (add_le_add ih le_rfl).trans
      (Real.add_rpow_le_rpow_add (sum_nonneg (fun j _ => hv j)) (hv _) hp)

theorem sum_height (h : Monotone u) (hp : 1 ≤ p) (x y : ℝ) (n : ℕ) :
    ∑ j ∈ range n, |band (u j) (u (j+1)) x-band (u j) (u (j+1)) y|^p ≤
      |x-y|^p :=
  (sum_powers (fun _ => abs_nonneg _) hp n).trans
    (Real.rpow_le_rpow (sum_nonneg (fun _ _ => abs_nonneg _)) (split_bands h x y n)
      (zero_le_one.trans hp))

def slab {X : Type*} (f : X → ℝ) (u : ℕ → ℝ) (k : ℕ) (x : X) :=
  band (u k) (u (k+1)) (f x)

theorem one_height (a b x y : ℝ) (h : a ≤ b) :
    |band a b x - band a b y| ≤ |x-y| := by
  let u (n : ℕ) := if n = 0 then a else b
  have hu : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n
    cases n <;> simp [u,h]
  simpa [u] using split_bands hu x y 1

end NonLocalLib.Application.F1.Endpoint
