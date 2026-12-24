module

public import NonLocalLib.Application.S12DualPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# S12 · One-cell pairings with all integer translates
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set MeasureTheory Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

def testCell : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator dualPoly

theorem test_restrict (f : ℝ → ℝ) :
    (∫ t, testCell t * f t) = ∫ t in Ioc (0:ℝ) 1, dualPoly t * f t := by
  unfold testCell
  simp only [← indicator_mul_left]
  rw [integral_indicator measurableSet_Ioc]

theorem phi_edge {r : ℝ} (e : 1 ≤ r) : phi r = 0 := by
  rw [phi,ite_eq_right (by intro b; linarith only [b.2,e])]
  split
  next b => rw [le_antisymm b.2 e]; norm_num
  rfl

theorem test_shape (j : ℤ) :
    (∫ t, testCell t * phi (|t-j|/2)) = if j=0 then 1 else 0 := by
  rw [test_restrict (fun t => phi (|t-j|/2))]
  by_cases a : j = -1
  · subst j
    refine Eq.trans ?_ (dual_slot0.trans (by norm_num))
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    have e : t-(-1:ℤ) ∈ Icc (1:ℝ) 2 := by
      norm_num
      constructor <;> linarith only [ht.1,ht.2]
    rw [abs_of_nonneg (le_trans zero_le_one e.1),outer e]
    push_cast
    ring
  by_cases b : j = 0
  · subst j
    refine Eq.trans ?_ (dual_slot1.trans (by norm_num))
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [Int.cast_zero,sub_zero,abs_of_pos ht.1,inner (Ioc_subset_Icc_self ht)]
  by_cases c : j = 1
  · subst j
    refine Eq.trans ?_ (dual_slot2.trans (by norm_num))
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    have e : 1-t ∈ Icc (0:ℝ) 1 := ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    rw [Int.cast_one,abs_sub_comm,abs_of_nonneg e.1,inner e]
  by_cases d : j = 2
  · subst j
    refine Eq.trans ?_ (dual_slot3.trans (by norm_num))
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    have e : 2-t ∈ Icc (1:ℝ) 2 := ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    rw [Int.cast_ofNat,abs_sub_comm,abs_of_pos (zero_lt_one.trans_le e.1),outer e]
    ring
  rw [ite_eq_right b]
  trans (∫ _t in Ioc (0:ℝ) 1, (0:ℝ))
  swap
  · simp
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  have e : 1 ≤ |t-j|/2 := by
    rcases (show j ≤ -2 ∨ 3 ≤ j by omega) with p|p
    · have q : (j:ℝ) ≤ -2 := by exact_mod_cast p
      linarith only [q,ht.1,le_abs_self (t-j)]
    have q : 3 ≤ (j:ℝ) := by exact_mod_cast p
    linarith only [q,ht.2,neg_le_abs (t-j)]
  rw [phi_edge e,mul_zero]

theorem test_self (j : ℤ) :
    (∫ t, testCell t * testCell (t-j)) = if j=0 then 576 else 0 := by
  rw [test_restrict (fun t => testCell (t-j))]
  split
  next e =>
    subst j
    refine Eq.trans ?_ dual_slot4
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [Int.cast_zero,sub_zero,testCell,indicator_of_mem ht]
  next e =>
    trans (∫ _t in Ioc (0:ℝ) 1, (0:ℝ))
    swap
    · simp
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    have hn : t-j ∉ Ioc (0:ℝ) 1 := by
      intro he
      rcases (show j ≤ -1 ∨ 1 ≤ j by omega) with p|p
      · have q : (j:ℝ) ≤ -1 := by exact_mod_cast p
        linarith only [q,ht.1,he.2]
      have q : 1 ≤ (j:ℝ) := by exact_mod_cast p
      linarith only [q,ht.2,he.1]
    rw [testCell,indicator_of_notMem hn,mul_zero]

end NonLocalLib.Application.S12.Interpolation
