module

public import NonLocalLib.Application.E6ChamberResults
public import NonLocalLib.Application.E6ContinueComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A smooth approximation to the signed entropy slope
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Dissipation
open scoped ContDiff RealInnerProductSpace
variable {δ d x : ℝ}

theorem near_debt (hd : 0 < d) (x : ℝ) : |debt d x - min x 0| ≤ d := by
  rcases le_total 0 x with h|h
  · rw [debt_zero hd h,min_eq_right h,sub_self,abs_zero]
    exact hd.le
  have hx := (debt_lipschitz d).dist_le_mul x 0
  rw [debt_zero hd le_rfl,NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,sub_zero,
    sub_zero,abs_of_nonpos h,abs_le] at hx
  rw [min_eq_left h,abs_le]
  constructor <;> linarith only [hx.1,floor_nonneg hd x,hd]

theorem moving_debt {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => debt (ε n) (v n)) atTop (𝓝 (min x 0)) := by
  have he : Tendsto (fun n => dist (debt (ε n) (v n)) (min (v n) 0)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ε_lim
    rw [Real.dist_eq]
    exact near_debt (ε_pos n) _
  have hm := hv.min (tendsto_const_nhds (x := (0:ℝ)))
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := he.add (tendsto_iff_dist_tendsto_zero.mp hm)
  rw [add_zero] at h
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_triangle _ (min (v n) 0) _) h

def capper (d x : ℝ) := debt d (x-1) - debt d (x+1) - (debt d (-1) - debt d 1)

theorem capper_zero (d : ℝ) : capper d 0 = 0 := by simp [capper]

theorem capper_smooth (d : ℝ) : ContDiff ℝ ∞ (capper d) :=
  (((debt_smooth d).comp (contDiff_id.sub contDiff_const)).sub
    ((debt_smooth d).comp (contDiff_id.add contDiff_const))).sub contDiff_const

theorem capper_le (d x : ℝ) : |capper d x| ≤ 4 := by
  have h (u v : ℝ) := (debt_lipschitz d).dist_le_mul u v
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
  exact (abs_sub _ _).trans ((add_le_add (h (x-1) (x+1)) (h (-1) 1)).trans
    (by rw [show x-1-(x+1) = -2 by ring]; norm_num))

theorem capper_deriv (hd : 0 < d) (x : ℝ) :
    deriv (capper d) x ∈ Icc (0:ℝ) 1 := by
  have h := ((((debt_deriv d (x-1)).comp x ((hasDerivAt_id' x).sub_const 1)).sub
    ((debt_deriv d (x+1)).comp x ((hasDerivAt_id' x).add_const 1))).sub_const
    (debt d (-1) - debt d 1))
  change HasDerivAt (capper d) (tilt d (x-1)*1-tilt d (x+1)*1) x at h
  rw [h.deriv,mul_one,mul_one]
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (Real.smoothTransition.nonneg _) |>.trans
    (Real.smoothTransition.le_one _)⟩
  exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right
    (by linarith only : -(x+1) ≤ -(x-1)) hd.le)

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
