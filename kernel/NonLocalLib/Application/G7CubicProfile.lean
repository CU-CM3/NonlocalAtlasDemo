module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · A concrete C² profile meeting (11) and the strict condition (12)
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

def truncated (n : ℕ) (x : ℝ) := (max 0 x)^n

theorem trunc_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (truncated (n+2)) (((n:ℝ)+2)*truncated (n+1) x) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · have he : truncated (n+1) x = 0 := by simp [truncated,max_eq_left h.le]
    rw [he,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [truncated,max_eq_left hy.le]
  · simp only [hasDerivAt_iff_tendsto_slope_zero,zero_add,truncated,max_self,
      zero_pow (by omega : n+2 ≠ 0),zero_pow (by omega : n+1 ≠ 0),sub_zero,mul_zero,smul_eq_mul]
    have hc : Continuous (truncated (n+1)) := by unfold truncated; fun_prop
    have ht : Tendsto (truncated (n+1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [truncated] using (hc.continuousAt (x:=0)).continuousWithinAt (s:={0}ᶜ) |>.tendsto
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    by_cases hp : y ≤ 0
    · simp [truncated,max_eq_left hp]
    have hh := lt_of_not_ge hp
    rw [truncated,max_eq_right hh.le,pow_succ _ (n+1)]
    field_simp
  unfold truncated
  rw [max_eq_right h.le]
  have hd : HasDerivAt (fun y : ℝ => y^(n+2)) (((n:ℝ)+2)*x^(n+1)) x := by
    simpa [Pi.pow_def] using (hasDerivAt_id' x).pow (n+2)
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with y hy
  rw [max_eq_right hy.le]

theorem truncated_smooth : ContDiff ℝ 2 (truncated 3) := by
  have hc : ContDiff ℝ 1 (truncated 2) := by
    rw [show (1 : WithTop ℕ∞) = 0+1 by norm_num,contDiff_succ_iff_deriv]
    refine ⟨fun x => (trunc_deriv 0 x).differentiableAt,by simp,?_⟩
    rw [show deriv (truncated 2) = fun x => ((0:ℕ)+2:ℝ)*truncated 1 x from
      funext fun x => (trunc_deriv 0 x).deriv,contDiff_zero]
    unfold truncated
    fun_prop
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv]
  refine ⟨fun x => (trunc_deriv 1 x).differentiableAt,by simp,?_⟩
  rw [show deriv (truncated 3) = fun x => ((1:ℕ)+2:ℝ)*truncated 2 x from
    funext fun x => (trunc_deriv 1 x).deriv]
  exact contDiff_const.mul hc

def Φ (r : ℝ) := truncated 3 (2-r)

theorem smooth : ContDiff ℝ 2 Φ := truncated_smooth.comp (contDiff_const.sub contDiff_id)

end NonLocalLib.Application.G7.Endpoint
