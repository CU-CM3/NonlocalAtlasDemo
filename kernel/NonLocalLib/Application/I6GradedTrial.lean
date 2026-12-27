module

public import NonLocalLib.Application.I6GradedLayer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One permissible continuous piecewise affine test per mode
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}


def trial (s m Y γ : ℝ) (M k : ℕ) := value s m Y (level Y γ M (max k 1))

def layerWork (s m Y γ : ℝ) (M : ℕ) (w : ℕ → ℝ) (k : ℕ) :=
  work s m (level Y γ M k) (level Y γ M (k+1)) (w k) (w (k+1))

def energySum (s m Y γ : ℝ) (M : ℕ) (w : ℕ → ℝ) :=
  ∑ k ∈ Finset.range M, layerWork s m Y γ M w k

def payment (s m Y γ : ℝ) (M k : ℕ) :=
  trial s m Y γ M k * current s m Y (level Y γ M k)

theorem trial_top (hM : 0 < M) (s m Y γ : ℝ) : trial s m Y γ M M = 0 := by
  rw [trial,max_eq_left hM,level_top hM,value_top]

theorem payment_top (hM : 0 < M) (s m Y γ : ℝ) : payment s m Y γ M M = 0 := by
  rw [payment,trial_top hM,zero_mul]

theorem payment_zero (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 < Y) (hg : 0 < γ)
    (M : ℕ) : payment s m Y γ M 0 = trial s m Y γ M 0 * constant s := by
  rw [payment,level_zero hg,current_bottom hs hm hY.le]

theorem layer_error (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hY : 0 < Y)
    (hg : 3 ≤ γ*(2*s)) (hM : 0 < M) (hk : k < M) :
    layerWork s m Y γ M (trial s m Y γ M) k +
        (payment s m Y γ M (k+1) - payment s m Y γ M k) ≤
      (gradeFactor s γ * Y^(2*s)) * ((k:ℝ)+1)^(γ*(2*s)-3) / (M:ℝ)^(γ*(2*s)) := by
  have hγ := zero_lt_one.trans (grade_lower hs hg)
  have hb := level_range hY hγ hM (Nat.succ_le_of_lt hk)
  rcases Nat.eq_zero_or_pos k with he|hp
  · subst k
    refine le_trans (b:=(0:ℝ)) ?_ ?_
    · rw [layerWork,payment_zero hs hm hY hγ,payment,level_zero hγ]
      change work s m 0 (level Y γ M 1) (value s m Y (level Y γ M 1)) (value s m Y (level Y γ M 1)) +
        (value s m Y (level Y γ M 1) * current s m Y (level Y γ M 1) -
         value s m Y (level Y γ M 1) * constant s) ≤ 0
      linarith [first_cell hs hm hb]
    have := gradeFactor_pos hs hγ
    positivity
  have ha := level_pos hY hγ hM hp
  have hab := level_strict hY hγ hM (Nat.lt_succ_self k)
  have h₁ := positive_cell hs hm ha hab hb.2 (level_ratio hY hγ M hp)
  have h₂ := graded_cost hs hY hg hM hp
  simp only [layerWork,payment,trial,max_eq_left (show 1 ≤ k from hp),
    max_eq_left (show 1 ≤ k+1 from Nat.succ_pos k)]
  linarith only [h₁,h₂]

end NonLocalLib.Application.I6.Graded
