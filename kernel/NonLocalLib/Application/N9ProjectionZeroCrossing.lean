module

public import NonLocalLib.Application.N9ProjectionZeroBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# N9 · Finite-frequency zeros in Figure 3.1

Du and Tian, arXiv:1805.08261v2 (2019), (3.9), Remark 6 and Figure 3.1, pp. 6–9.
https://arxiv.org/pdf/1805.08261v2

Both top-row examples have opposite signs at frequencies 1 and 7.
The bounds use rational moments of two and nine sine terms. Continuity
gives a real zero in (1,7). This concerns the plotted multiplier on real
frequencies, without asserting a zero at an integer lattice frequency.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit.WeakKernels
open MeasureTheory Set Real Filter Topology NonLocalLib.Application.N9.FixedHorizon

variable {d : ℕ} {a β t : ℝ}


def checkTwo (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, coeff 1 t i * planar (i+1)

def checkThree (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, coeff (3/2) t i * (1 / (2*(i:ℝ)+3))

lemma two (n : ℕ) (t : ℝ) : evaluated n 2 1 t = angular 2 * (π/2 * checkTwo n t) := by
  rw [evaluated, checkTwo]
  refine congrArg (angular 2 * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [theta_two]
  ring

lemma three (n : ℕ) (t : ℝ) : evaluated n 3 (3/2) t = angular 3 * checkThree n t := by
  simp only [evaluated,theta_three,checkThree]

lemma checkTwo_pos : 0 < checkTwo 2 1 := by
  norm_num [checkTwo,Finset.sum_range_succ,coeff,planar]

set_option maxHeartbeats 800000 in
lemma checkTwo_neg : checkTwo 9 7 < 0 := by
  norm_num [checkTwo,Finset.sum_range_succ,coeff,planar]

lemma checkThree_pos : 0 < checkThree 2 1 := by
  norm_num [checkThree,Finset.sum_range_succ,coeff]

set_option maxHeartbeats 800000 in
lemma checkThree_neg : checkThree 9 7 < 0 := by
  norm_num [checkThree,Finset.sum_range_succ,coeff]

def Crosses (d : ℕ) (β : ℝ) : Prop :=
  0 < gradient d (powerProfile d β) 1 1 ∧
    gradient d (powerProfile d β) 1 7 < 0 ∧
    ∃ t ∈ Ioo (1 : ℝ) 7, gradient d (powerProfile d β) 1 t = 0

lemma crosses (hd : 1 ≤ d) (ha : 0 ≤ a) (hβ : -1-β = a)
    (hp : 0 < evaluated 2 d a 1) (hn : evaluated 9 d a 7 < 0) :
    Crosses d β := by
  simp only [Crosses, symbol_formula hd, hβ]
  have h₁ := hp.trans_le (lower ha zero_le_one d)
  have h₂ := (upper ha (by norm_num : 0 ≤ (7:ℝ)) d 9 (by decide)).trans_lt hn
  obtain ⟨t,⟨ht,ht'⟩,hz⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 7)
    (symbol_continuous d ha).continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨h₂.le,h₁.le⟩)
  refine ⟨h₁,h₂,t,⟨ht.lt_of_ne ?_,ht'.lt_of_ne ?_⟩,hz⟩
  · rintro rfl
    exact h₁.ne' hz
  · rintro rfl
    exact h₂.ne hz

-- claim: N9-result-7@1
/-- The top two panels of Figure 3.1. The two-dimensional kernel
has β = −2 and the three-dimensional kernel has β = −5/2. For both
actual symbols the signs at 1 and 7 differ, with a finite real zero
strictly between those endpoints. -/
theorem figureCrossings : Crosses 2 (-2) ∧ Crosses 3 (-5/2) := by
  constructor
  · refine crosses (by decide) zero_le_one (by norm_num) ?_ ?_
    · rw [two]
      exact mul_pos (angular_pos _) (mul_pos (by positivity) checkTwo_pos)
    · rw [two]
      exact mul_neg_of_pos_of_neg (angular_pos _)
        (mul_neg_of_pos_of_neg (by positivity) checkTwo_neg)
  · refine crosses (by decide) (by positivity : 0 ≤ (3/2 : ℝ)) (by norm_num) ?_ ?_
    · rw [three]
      exact mul_pos (angular_pos _) checkThree_pos
    · rw [three]
      exact mul_neg_of_pos_of_neg (angular_pos _) checkThree_neg

#print axioms checkTwo_neg
#print axioms checkThree_neg
#print axioms figureCrossings

end NonLocalLib.Application.N9.LocalLimit.WeakKernels
