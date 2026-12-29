module
public import NonLocalLib.Kernel.TrajectoryCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform power control from an integrated work inequality
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Trajectory
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {u w : ℕ → ℝ → H} {L dL : ℝ → H} {P : ℕ → ℝ → ℝ}
  {T R B C D : ℝ}

theorem integrated_bound (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hL : ContinuousOn L (Icc 0 T)) (hd : ContinuousOn dL (Icc 0 T))
    (hX : ∀ n, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ R)
    (hi : ∀ n, P n 0 ≤ B) (hv : ∀ n, ‖w n 0‖^2/2 ≤ C)
    (h : ∀ n, ∀ t ∈ Icc 0 T, P n t + ‖w n t‖^2/2 - ⟪L t,u n t⟫ ≤
      P n 0 + ‖w n 0‖^2/2 - ⟪L 0,u n 0⟫ - ∫ s in (0 : ℝ)..t, ⟪dL s,u n s⟫) :
    ∃ A : ℝ, 0 < A ∧ ∀ n, ∀ t ∈ Icc 0 T, P n t + ‖w n t‖^2/2 ≤ A := by
  obtain ⟨l,hl⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  obtain ⟨m,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hm' := (norm_nonneg _).trans (hm 0 h0)
  refine ⟨max 1 (B+C+2*l*R+m*R*T),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro n t ht
  apply le_max_of_le_right
  have hp (s) (hs : s ∈ Icc 0 T) : |⟪L s,u n s⟫| ≤ l*R :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hl s hs) (hX n s hs) (norm_nonneg _) ((norm_nonneg _).trans (hl s hs)))
  have ha : |∫ s in (0:ℝ)..t, ⟪dL s,u n s⟫| ≤ m*R*T := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := m*R) ?_).trans ?_
    swap
    · rw [sub_zero,abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hm' hR)
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    have h₁ : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hm s h₁) (hX n s h₁) (norm_nonneg _) hm')
  linarith only [hi n,hv n,h n t ht,(abs_le.mp (hp 0 h0)).1,
    (abs_le.mp (hp t ht)).2,(abs_le.mp ha).1]

#print axioms integrated_bound

end NonLocalLib.Kernel.Trajectory
