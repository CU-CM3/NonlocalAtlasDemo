module

public import NonLocalLib.Application.E8BoundaryArithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded truncations preserve the Gagliardo class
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

def clip (k : ℕ) (a : ℝ) : ℝ := min k (max (- (k:ℝ)) a)

theorem clip_bound (k : ℕ) (a : ℝ) : |clip k a| ≤ (k:ℝ) :=
  abs_le.mpr ⟨le_min (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (le_max_left _ _),min_le_left _ _⟩

theorem clip_eq (ha : |a| ≤ (k:ℝ)) : clip k a = a :=
  by rw [clip,max_eq_right (abs_le.mp ha).1,min_eq_right (abs_le.mp ha).2]

theorem clip_lip (k : ℕ) (a b : ℝ) : |clip k a - clip k b| ≤ |a-b| := by
  unfold clip
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  exact max_le (by simp) ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) le_rfl))

def trim (k : ℕ) (u : X → ℝ) (x : X) := clip k (u x)

theorem trim_le (u : X → ℝ) (k : ℕ) (x : X) : ‖trim k u x‖ ≤ ‖u x‖ := by
  have h := clip_lip k (u x) 0
  rw [clip_eq (show |(0:ℝ)| ≤ (k:ℝ) by simp),sub_zero,sub_zero] at h
  exact h.trans_eq (Real.norm_eq_abs _).symm

theorem jump_trim_le (s : ℝ) (u : X → ℝ) (k : ℕ) (z : X × X) :
    ‖jump s (trim k u) z‖ ≤ ‖jump s u z‖ := by
  simp only [jump,norm_mul]
  exact mul_le_mul_of_nonneg_right (clip_lip k _ _) (norm_nonneg _)

theorem Whole.trimmed (hu : Whole s u) (k : ℕ) : Whole s (trim k u) := by
  have hm : Measurable (trim k u) := measurable_const.inf (measurable_const.sup hu.meas)
  exact ⟨hm,hu.field.mono hm.aestronglyMeasurable (ae_of_all _ (trim_le _ k)),
    hu.diff.mono (jump_meas hm s).aestronglyMeasurable (ae_of_all _ (jump_trim_le _ _ k))⟩

end NonLocalLib.Application.E8.Boundary
