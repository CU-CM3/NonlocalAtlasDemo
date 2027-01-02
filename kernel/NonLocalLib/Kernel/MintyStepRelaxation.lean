module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.MetricSpace.Contracting
public import NonLocalLib.Kernel.MintyStepLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A quantitative contraction for the regularized equation
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MintyStep

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {F : X → X} {K : ℝ} {S : Set X} {x y : X}

variable {h : ℝ} {L : ℝ≥0}

omit [CompleteSpace X] in
theorem rate (hh : 0 < h) (L : ℝ≥0) : ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ b < 1 ∧
    a*(h+L)^2 = h ∧ b^2 = 1-a*h := by
  let a := h/(h+L)^2
  have ha : 0 < a := by unfold a; positivity
  have he : a*(h+L)^2 = h := div_mul_cancel₀ _ (by positivity)
  have hb : 0 ≤ 1-a*h := by
    have hl := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hh.le (show h ≤ h+L by simp) 2) ha.le
    rw [he] at hl
    exact sub_nonneg.mpr (le_of_mul_le_mul_right (by linarith only [hl] : a*h*h ≤ 1*h) hh)
  refine ⟨a,Real.sqrt (1-a*h),ha,Real.sqrt_nonneg _,?_,he,Real.sq_sqrt hb⟩
  exact (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith only [mul_pos ha hh])

omit [CompleteSpace X] in
theorem gap (hm : Ordered F) (hl : LipschitzWith L F) (hh : 0 < h)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (he : a*(h+L)^2 = h) (hg : b^2 = 1-a*h)
    (x y : X) :
    ‖(x-y) - a • (F x-F y + h • (x-y))‖ ≤ b * ‖x-y‖ := by
  have h₁ : ‖F x-F y + h • (x-y)‖ ≤ (h+L)*‖x-y‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg hh.le]
    linarith only [hl.norm_sub_le x y]
  have h₂ : ⟪x-y,F x-F y+h • (x-y)⟫ ≥ h*‖x-y‖^2 := by
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_left (hm x y)
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg ha.le,real_inner_smul_right,
    mul_pow,mul_pow,hg]
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (sq_nonneg a)
  rw [mul_pow,show a^2*((h+L)^2*‖x-y‖^2) = a*h*‖x-y‖^2 by
    rw [show a^2*((h+L)^2*‖x-y‖^2) = a*(a*(h+L)^2)*‖x-y‖^2 by ring,he]] at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ ha.le]

theorem resolvent (hm : Ordered F) (hl : LipschitzWith L F) (hh : 0 < h) (y : X) :
    ∃ x, F x + h • x = y := by
  obtain ⟨a,b,ha,hb,hb',he,hg⟩ := rate hh L
  let P := fun x => x - a • (F x + h • x - y)
  have hp : ContractingWith ⟨b,hb⟩ P := by
    refine ⟨hb',LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    rw [dist_eq_norm,dist_eq_norm,show P x-P z = (x-z)-a • (F x-F z+h • (x-z)) by
      unfold P
      simp only [smul_sub,smul_add]
      abel]
    exact gap hm hl hh ha hb he hg x z
  let x := ContractingWith.fixedPoint P hp
  have hfix : x - a • (F x + h • x - y) = x := hp.fixedPoint_isFixedPt
  exact ⟨x,sub_eq_zero.mp ((smul_eq_zero.mp (sub_eq_self.mp hfix)).resolve_left ha.ne')⟩

end NonLocalLib.Kernel.MintyStep
