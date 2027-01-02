module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.MetricSpace.Contracting
public import NonLocalLib.Kernel.MintyStepCluster
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Minty identification for a bounded approximate equation
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MintyStep

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {F : X → X} {K : ℝ} {S : Set X} {x y : X}

omit [CompleteSpace X] in
theorem minty (hf : Continuous F) (h : ∀ z, 0 ≤ ⟪x-z,y-F z⟫) : F x = y := by
  let d := y-F x
  have ht : Tendsto (fun t : ℝ => ⟪d,y-F (x+t • d)⟫) (𝓝[>] 0) (𝓝 ⟪d,d⟫) := by
    have he : Continuous (fun t : ℝ => ⟪d,y-F (x+t • d)⟫) := by fun_prop
    have ha := he.continuousAt (x := 0)
    simpa only [ContinuousWithinAt,zero_smul,add_zero,d] using ha.continuousWithinAt (s := Ioi 0)
  have hb : ⟪d,d⟫ ≤ 0 := by
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have he := h (x+t • d)
    rw [show x-(x+t • d) = -(t • d) by abel,inner_neg_left,real_inner_smul_left] at he
    exact nonpos_of_mul_nonpos_right (neg_nonneg.mp he) ht'
  rw [real_inner_self_eq_norm_sq] at hb
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))))).symm

def Ordered (F : X → X) := ∀ u v, 0 ≤ ⟪u-v,F u-F v⟫

theorem solve (hf : Continuous F) (hm : Ordered F) (hc : IsClosed S) (hv : Convex ℝ S)
    (u : ℕ → X) (hs : ∀ n, u n ∈ S) (hb : ∀ n, ‖u n‖ ≤ K)
    (ht : Tendsto (fun n => F (u n)) atTop (𝓝 y)) :
    ∃ x ∈ S, ‖x‖ ≤ K ∧ F x = y := by
  obtain ⟨x,hx,hx',l,hl,h',hw⟩ := cluster hc hv u hs hb
  refine ⟨x,hx,hx',minty hf ?_⟩
  intro z
  have h₀ : Tendsto (fun n => (K+‖z‖)*‖F (u n)-y‖) l (𝓝 0) := by
    simpa using (((ht.mono_left h').sub_const y).norm.const_mul (K+‖z‖))
  have h₁ := ((hw (y-F z)).sub_const ⟪z,y-F z⟫).add h₀
  rw [add_zero,← inner_sub_left] at h₁
  apply ge_of_tendsto h₁
  filter_upwards with n
  have he := (real_inner_le_norm (u n-z) (F (u n)-y)).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add_left (hb n) _))
      (norm_nonneg _))
  have ha := hm (u n) z
  rw [← inner_sub_left]
  rw [inner_sub_right] at he ha ⊢
  linarith only [he,ha]

#print axioms solve

end NonLocalLib.Kernel.MintyStep
