module

public import NonLocalLib.Application.G8InteriorMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic radii and their geometric tails
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {R t : ℝ}

def rad (R : ℝ) (i : ℕ) := R * ((1:ℝ)/2)^i

theorem rad_zero (R : ℝ) : rad R 0 = R := by simp [rad]

theorem rad_succ (R : ℝ) (i : ℕ) : rad R (i+1) = rad R i/2 := by
  unfold rad
  rw [pow_succ]
  ring

theorem rad_pos (h : 0 < R) (i : ℕ) : 0 < rad R i := by unfold rad; positivity

theorem rad_anti (h : 0 < R) : Antitone (rad R) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [rad_succ]
  linarith [rad_pos h i]

theorem rad_le (h : 0 < R) (i : ℕ) : rad R i ≤ R :=
  (rad_anti h (Nat.zero_le i)).trans_eq (rad_zero _)

theorem rad_max (h : 0 < R) (i j : ℕ) :
    max (rad R i) (rad R j) = rad R (min i j) := by
  rcases le_total i j with ht|ht
  · rw [min_eq_left ht,max_eq_left (rad_anti h ht)]
  rw [min_eq_right ht,max_eq_right (rad_anti h ht)]

theorem rad_lim (R : ℝ) : Tendsto (rad R) atTop (𝓝 0) := by
  unfold rad
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul R

theorem rad_lim_pos (h : 0 < R) : Tendsto (rad R) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨rad_lim _,Eventually.of_forall (rad_pos h)⟩

theorem halves (ht : 0 < t) (ht' : t < R) :
    ∃ i, rad R (i+1) ≤ t ∧ t < rad R i := by
  have ex : ∃ i, rad R i ≤ t :=
    ((rad_lim R).eventually (gt_mem_nhds ht)).exists.imp fun _ hi => le_of_lt hi
  have hi := Nat.find_spec ex
  generalize he : Nat.find ex = i at hi
  cases i with
  | zero => rw [rad_zero] at hi; exact False.elim (ht'.not_ge hi)
  | succ i => exact ⟨i,hi,lt_of_not_ge (Nat.find_min ex (show i < Nat.find ex by omega))⟩

end NonLocalLib.Application.G8.Interior
