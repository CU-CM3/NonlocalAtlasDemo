module

public import NonLocalLib.Application.I3MomentRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two adjacent directional moments in a first variation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3.Moment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace FourierTransform
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t : ℝ} {k : ℕ}
local notation "X" => Space n

variable {u g : Space n → ℝ} {w f : Space n → ℂ}
variable {x y v c : Space n} {Ω : Set (Space n)}

def variation (u : X → ℝ) (d : ℝ) (k : ℕ) (v x y : X) :=
  d * term u (d+2) (k+1) v x y - (k:ℝ) * ‖v‖^2 * term u d (k-1) v x y

theorem term_deriv (hu : Gap u Ω) (d : ℝ) (k : ℕ) (y : X) (hx : ray x v t ∈ Ω) :
    HasDerivAt (fun q => term u d k v (ray x v q) y)
      (variation u d k v (ray x v t) y) t := by
  by_cases he : y = ray x v t
  · simp [variation,term,hu.zero y (he ▸ hx)]
    exact hasDerivAt_const _ _
  have h := (((along_deriv x v y t).pow k).const_mul (u y)).mul (radial_deriv d he)
  unfold variation term
  rw [pow_succ]
  convert h using 1
  simp only [Pi.pow_apply]
  ring

theorem order_next (h : (n:ℝ) < d-k) : (n:ℝ) < d+2-((k+1:ℕ):ℝ) := by
  simp only [Nat.cast_add,Nat.cast_one]
  linarith

theorem order_prev (h : (n:ℝ) < d-k) : (n:ℝ) < d-((k-1:ℕ):ℝ) := by
  exact h.trans_le (sub_le_sub_left (Nat.cast_le.mpr (Nat.sub_le _ _)) _)

theorem vary_integral (hu : Gap u Ω) (hx : x ∈ Ω) (v : X) (hd : (n:ℝ) < d-k) :
    (∫ y, variation u d k v x y) =
    d * moment u (d+2) (k+1) v x - (k:ℝ) * ‖v‖^2 * moment u d (k-1) v x := by
  unfold variation moment
  rw [integral_sub ((term_int hu hx v (order_next hd)).const_mul _)
    ((term_int hu hx v (order_prev hd)).const_mul _),integral_const_mul,integral_const_mul]

end NonLocalLib.Application.I3.Moment
