module

public import NonLocalLib.Application.E8BoundaryPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integral of the squared increments at one scale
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

theorem level_int (hf : MemLp f 2 volume) (v : X) (q : ℝ) (k : ℕ) :
    Integrable (level v f q k) ∧
      (∫ x, level v f q k x) = (2:ℝ)^k * movesq f (step v (k+1)) / q^k := by
  have ha (i : ℕ) : MemLp (nodes v f k i) 2 volume :=
    (inc_lp hf (step v (k+1))).comp_measurePreserving
      (measurePreserving_add_right volume ((i:ℝ) • step v k))
  have he (i : ℕ) : (∫ x, nodes v f k i x^2) = movesq f (step v (k+1)) :=
    integral_add_right_eq_self (μ:=volume) (fun x => inc f (step v (k+1)) x^2) ((i:ℝ) • step v k)
  have hi : ∀ i ∈ Finset.range (2^k), Integrable (fun x => nodes v f k i x^2) :=
    fun i _ => sq_int (ha i)
  refine ⟨(integrable_finsetSum _ hi).div_const _,?_⟩
  unfold level
  rw [integral_div,integral_finsetSum _ hi]
  simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem level_estimate [NeZero n] (hs : 0 < s) (hf : Whole s f) (v : X) (k : ℕ) :
    (∫ x, level v f (decay s) k x) ≤
      decay s ^ k * (directionConst s v * energy s f) := by
  have hq := pow_pos (decay_pos s) k
  rw [(level_int hf.field v _ k).2]
  apply (div_le_iff₀ hq).mpr
  refine (mul_le_mul_of_nonneg_left (translation hs hf (step v (k+1)))
    (show 0 ≤ (2:ℝ)^k by positivity)).trans_eq ?_
  rw [← mul_assoc,step_rate]
  ring

end NonLocalLib.Application.E8.Boundary
