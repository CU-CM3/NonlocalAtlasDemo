module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierOperator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · a monotone averaging operator that also covers isolated vertices
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {Y J : Type*} [Fintype J] {M : ℝ}

def relax (X : J → Y) (a : Y → Y → ℝ) (x : Y) (v : Y → ℝ) :=
  (v x + ∑ j, a x (X j) * v (X j))/(1 + ∑ j, a x (X j))

theorem monotone (X : J → Y) {a : Y → Y → ℝ} (ha : ∀ x y, 0 ≤ a x y) (x : Y) :
    Monotone (relax X a x) := by
  intro u v huv
  have hd : 0 ≤ 1 + ∑ j, a x (X j) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => ha _ _)
  exact div_le_div_of_nonneg_right (add_le_add (huv x) (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (huv (X j)) (ha _ _))) hd

theorem preserve (X : J → Y) {a : Y → Y → ℝ} (ha : ∀ x y, 0 ≤ a x y) (x : Y) (m : ℝ) :
    relax X a x (fun _ => m) = m := by
  have hd : 0 < 1 + ∑ j, a x (X j) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => ha _ _)
  rw [relax,div_eq_iff hd.ne',← Finset.sum_mul]
  ring

theorem residual_zero (X : J → Y) {a : Y → Y → ℝ} (ha : ∀ x y, 0 ≤ a x y) (x : Y)
    (v : Y → ℝ) (he : relax X a x v = v x) : (∑ j, a x (X j) * (v (X j)-v x)) = 0 := by
  have hd : 0 < 1 + ∑ j, a x (X j) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => ha _ _)
  rw [relax,div_eq_iff hd.ne'] at he
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  linarith

def iterate (X : J → Y) (a : Y → Y → ℝ) (ha : ∀ x y, 0 ≤ a x y)
    (s : Set Y) (v : Y → Icc (-M) M) :
    (Y → Icc (-M) M) →o (Y → Icc (-M) M) where
  toFun u x := if x ∈ s then v x else
    ⟨relax X a x (fun y => (u y).val),by
      constructor
      · refine (preserve X ha x (-M)).symm.le.trans ?_
        exact monotone X ha x fun y => (u y).property.1
      · refine le_trans ?_ (preserve X ha x M).le
        exact monotone X ha x fun y => (u y).property.2⟩
  monotone' := by
    intro u w huw x
    dsimp only
    split
    · exact le_rfl
    exact monotone X ha x (show (fun y => (u y).val) ≤ fun y => (w y).val from fun y => huw y)

end NonLocalLib.Application.G8.PowerBarrier
