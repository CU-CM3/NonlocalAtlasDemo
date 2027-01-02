module

public import NonLocalLib.Application.A7ExteriorLaw
public import NonLocalLib.Application.A7RadialData
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · A radial law that leaves the entire first space stationary after scaling
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth.Shell

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup ProfileFlow RadialMoment
open Jump.Square Real

def interval := Ioo (-1:ℝ) 1

def tent (z : ℝ) := max 0 (1 - |‖z‖ - 3|)

theorem kernel :
    ∃ J : ℝ → ℝ, TestLaw J ∧ ∀ x ∈ interval, ∀ y ∈ interval, J (x-y) = 0 := by
  have hc : HasCompactSupport tent := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 4)
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    by_contra! h
    apply hz
    exact max_eq_left (by linarith [le_abs_self (‖z‖ - 3)])
  have hr : Radial tent := fun x y h => by unfold tent; rw [h]
  have hp : 0 < tent 3 := by norm_num [tent,Real.norm_eq_abs]
  obtain ⟨c,_,h⟩ := Fifth.normalize hr (by unfold tent; fun_prop) hc
    (fun _ => le_max_left _ _) (by norm_num : (3:ℝ) ≠ 0) hp
  refine ⟨_,h,fun x hx y hy => ?_⟩
  have hs : ‖x-y‖ ≤ 2 := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have he : tent (x-y) = 0 :=
    max_eq_left (by linarith [neg_le_abs (‖x-y‖ - 3)])
  exact mul_eq_zero_of_right c he

theorem level {J : ℝ → ℝ} {w : SquareData interval}
    (hw : FirstLevel J interval w)
    (h : ∀ x ∈ interval, ∀ y ∈ interval, J (x-y) = 0) : firstValue J interval = 1 := by
  by_contra hn
  have hi := ae_restrict_mem (μ:=volume) (show MeasurableSet interval from measurableSet_Ioo)
  apply hw.2.2.2.1
  apply Lp.ext
  filter_upwards [hw.2.2.2.2.2.1,hi,Lp.coeFn_zero ℝ 2 (volume.restrict interval)]
    with x hx hy hz
  have hg : gain J interval w x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hi] with y hu
    rw [h x hy y hu,zero_mul,Pi.zero_apply]
  rw [hz,Pi.zero_apply]
  exact (mul_eq_zero.mp (hx.trans hg)).resolve_left (sub_ne_zero.mpr (Ne.symm hn))

end NonLocalLib.Application.A7.Fifth.Shell
