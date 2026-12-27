module

public import NonLocalLib.Application.E8BoundaryBall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional L² translation modulus from the full energy

This proof uses the whole-space Gagliardo seminorm. No trace theorem or extension bound for a particular extension operator is assumed.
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

def transConst (n : ℕ) (s : ℝ) := 4 * (2:ℝ)^((n:ℝ)+2*s) / ballVolume n

theorem transConst_pos (n : ℕ) (s : ℝ) : 0 < transConst n s := by
  have h := ballVolume_pos n
  unfold transConst
  positivity

theorem translation [NeZero n] (hs : 0 < s) (hf : Whole s f) (h : X) :
    movesq f h ≤ transConst n s * ‖h‖^(2*s) * energy s f := by
  have hv := ballVolume_pos n
  have ht := transConst_pos n s
  have he := energy_nn s f
  by_cases hz : h = 0
  · have hz' : movesq f h = 0 := by simp [hz,movesq,sq,inc]
    rw [hz']
    positivity
  have hp := norm_pos_iff.mpr hz
  have hm := movesq_ball hs hf h
  rw [vol_scale hp.le,Real.mul_rpow (by norm_num) hp.le,
    Real.rpow_add hp (n:ℝ) (2*s),Real.rpow_natCast] at hm
  refine (mul_le_mul_iff_right₀ (show 0 < ‖h‖^n * ballVolume n by positivity)).mp
    (hm.trans ?_)
  calc
    _ ≤ 4 * (2^((n:ℝ)+2*s) * (‖h‖^n * ‖h‖^(2*s))) * energy s f :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nn _ _)) (by positivity)
    _ = _ := by unfold transConst;field_simp

end NonLocalLib.Application.E8.Boundary
