module

public import NonLocalLib.Application.I6GradedDualRamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation of the trace on one vertical ramp
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open H7Continue Reference
variable {d N M k : ℕ} {h C A ρ s Y γ a b r t : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {y : ℝ} {u v : F}
open NonLocalLib.Kernel.Extension
namespace Cylinder

theorem evaluated (B : Base H F) (hs : s ∈ Ioo (0:ℝ) 1)
    (r : ℝ) (v : F) (x : H) (hy : 0 < y) :
    ⟪testing F s x y,ramp B s r v y⟫ = (Iic r).indicator (fun _ => -⟪B.inc v,x⟫) y := by
  by_cases h : y ≤ r
  · rw [ramp,ite_eq_left h,indicator_of_mem (mem_Iic.mpr h),testing,
      real_inner_smul_left,real_inner_smul_right,← mul_assoc,cancellation hs hy,one_mul,
      WithLp.prod_inner_apply]
    change ⟪(0:F),(y-r) • v⟫ + ⟪-x,B.inc v⟫ = _
    rw [inner_zero_left,zero_add,inner_neg_left,real_inner_comm]
  rw [ramp,ite_eq_right h,indicator_of_notMem (mt mem_Iic.mp h),inner_zero_right]

variable [CompleteSpace H] [CompleteSpace F]

def bottom (S : Scale s Y) : Space F H Y →L[ℝ] H := (dual F S).adjoint

theorem bottom_atom (B : Base H F) (S : Scale s Y) (hr : r ∈ Icc (0:ℝ) Y) (v : F) :
    bottom S (atom B S r v) = (-r) • B.inc v := by
  apply ext_inner_right ℝ
  intro x
  rw [bottom,ContinuousLinearMap.adjoint_inner_left,real_inner_comm,L2.inner_def,
    real_inner_smul_left]
  have he : Iic r ∩ Ioc 0 Y = Ioc 0 r := by
    ext y
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,⟨h.1,h.2.trans hr.2⟩⟩⟩
  refine (integral_congr_ae (g:=(Iic r).indicator (fun _ => -⟪B.inc v,x⟫)) ?_).trans ?_
  · filter_upwards [dual_rep F S x,atom_rep B S r v,ae_restrict_mem measurableSet_Ioc] with y ha hb hy
    rw [ha,hb]
    exact evaluated B S.order r v x hy.1
  rw [integral_indicator measurableSet_Iic,measure,Measure.restrict_restrict measurableSet_Iic,
    he,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,max_eq_left hr.1]
  ring

#print axioms bottom_atom

end Cylinder

end NonLocalLib.Application.I6.Graded
