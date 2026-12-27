module

public import NonLocalLib.Application.E8BoundaryDyadic
public import NonLocalLib.Application.E8BoundaryTranslation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric decay for orders above one half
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

def decay (s : ℝ) := Real.sqrt (2*(1/2:ℝ)^(2*s))

theorem decay_pos (s : ℝ) : 0 < decay s := by unfold decay;positivity

theorem decay_sq (s : ℝ) : decay s ^ 2 = 2*(1/2:ℝ)^(2*s) :=
  Real.sq_sqrt (by positivity)

theorem decay_lt (hs : 1/2 < s) : decay s < 1 := by
  have h := Real.rpow_lt_rpow_of_exponent_gt (x:=1/2) (by norm_num) (by norm_num)
    (show 1 < 2*s by linarith)
  rw [Real.rpow_one] at h
  exact (Real.sqrt_lt (by positivity) zero_le_one).mpr (by linarith)

theorem geom_bound (hp : 0 < q) (hl : q < 1) (k : ℕ) :
    (∑ j ∈ Finset.range k, q^j) ≤ 1/(1-q) := by
  rw [geom_sum_eq hl.ne k,← neg_div_neg_eq,neg_sub,neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [pow_pos hp k]) (by linarith)

def directionConst (s : ℝ) (v : X) := transConst n s * (1/2:ℝ)^(2*s) * ‖v‖^(2*s)

theorem direction_nn (s : ℝ) (v : X) : 0 ≤ directionConst s v := by
  have h := transConst_pos n s
  unfold directionConst
  positivity

theorem step_rate (s : ℝ) (v : X) (k : ℕ) :
    (2:ℝ)^k * (transConst n s * ‖step v (k+1)‖^(2*s)) =
      (decay s ^ k)^2 * directionConst s v := by
  have ht : ((1/2:ℝ)^k)^(2*s) = ((1/2:ℝ)^(2*s))^k := by
    rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_mul_natCast (by norm_num),mul_comm (k:ℝ)]
  rw [step_norm,Real.mul_rpow (by positivity) (norm_nonneg _),pow_succ,
    Real.mul_rpow (by positivity) (by positivity),ht,← pow_mul,mul_comm k 2,
    pow_mul,decay_sq,mul_pow,directionConst]
  ring

end NonLocalLib.Application.E8.Boundary
