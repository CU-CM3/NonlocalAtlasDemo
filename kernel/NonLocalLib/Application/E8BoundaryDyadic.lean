module

public import NonLocalLib.Application.E8BoundaryDense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic increments along a fixed segment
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

def step (v : X) (k : ℕ) := ((1/2:ℝ)^k) • v

def point (v : X) (k i : ℕ) (x : X) := x + (i:ℝ) • step v k

theorem step_eq (v : X) (k : ℕ) : (2:ℝ) • step v (k+1) = step v k := by
  rw [step,step,smul_smul,pow_succ,show 2*((1/2:ℝ)^k * (1/2)) = (1/2:ℝ)^k by ring]

theorem step_norm (v : X) (k : ℕ) : ‖step v k‖ = (1/2:ℝ)^k * ‖v‖ := by
  rw [step,norm_smul,Real.norm_of_nonneg (by positivity)]

theorem step_small (v : X) (he : 0 < ε) : ∃ m, ‖step v m‖ < ε := by
  have h : Tendsto (fun k => ‖step v k‖) atTop (𝓝 0) := by
    simpa only [step_norm,zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num)
        (by norm_num)).mul_const ‖v‖
  exact (h.eventually (gt_mem_nhds he)).exists

theorem point_zero (v x : X) (k : ℕ) : point v k 0 x = x := by simp [point]

theorem point_succ (v x : X) (k i : ℕ) :
    point v k (i+1) x = point v k i x + step v k := by
  rw [point,point,Nat.cast_succ,add_smul,one_smul,add_assoc]

theorem point_even (v x : X) (k i : ℕ) :
    point v (k+1) (2*i) x = point v k i x := by
  rw [point,point,Nat.cast_mul,Nat.cast_ofNat,mul_comm,← smul_smul,step_eq]

theorem point_end (v x : X) (k : ℕ) : point v k (2^k) x = x+v := by
  rw [point,step,Nat.cast_pow,Nat.cast_ofNat,smul_smul,← mul_pow]
  norm_num

end NonLocalLib.Application.E8.Boundary
