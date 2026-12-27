module

public import NonLocalLib.Application.E8BoundaryRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Cauchy control for the values at all dyadic points
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

variable {q : ℝ} {i j : ℕ}

def nodes (v : X) (f : X → ℝ) (k i : ℕ) (x : X) :=
  inc f (step v (k+1)) (point v k i x)

def level (v : X) (f : X → ℝ) (q : ℝ) (k : ℕ) (x : X) :=
  (∑ i ∈ Finset.range (2^k), nodes v f k i x ^ 2) / q^k

def gridEnergy (v : X) (f : X → ℝ) (q : ℝ) (k : ℕ) (x : X) :=
  f x ^ 2 + ∑ j ∈ Finset.range k, level v f q j x

def mass (q : ℝ) (k : ℕ) := 1 + ∑ j ∈ Finset.range k, q^j

theorem level_nn (hq : 0 < q) (v : X) (f : X → ℝ) (k : ℕ) (x : X) :
    0 ≤ level v f q k x := by unfold level;positivity

theorem gridEnergy_nn (hq : 0 < q) (v : X) (f : X → ℝ) (k : ℕ) (x : X) :
    0 ≤ gridEnergy v f q k x :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => level_nn hq _ _ _ _)

theorem mass_pos (hq : 0 < q) (k : ℕ) : 0 < mass q k := by unfold mass;positivity

theorem weighted {a b w z r t : ℝ} (hw : 0 < w) (hr : 0 < r)
    (ha : a^2 ≤ w*z) (hb : b^2 ≤ r*t) : (a+b)^2 ≤ (w+r)*(z+t) := by
  apply (mul_le_mul_iff_right₀ (mul_pos hw hr)).mp
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ (w+r)*r by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ (w+r)*w by positivity)
  linarith only [h₁,h₂,sq_nonneg (r*a-w*b)]

theorem node_sq (hq : 0 < q) (v : X) (f : X → ℝ) (x : X) (hi : i < 2^k) :
    nodes v f k i x ^ 2 ≤ q^k * level v f q k x := by
  unfold level
  rw [mul_div_cancel₀ _ (pow_pos hq k).ne']
  exact Finset.single_le_sum (f:=fun j => nodes v f k j x ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.mpr hi)

end NonLocalLib.Application.E8.Boundary
