module
public import NonLocalLib.Kernel.SliceCells
public import NonLocalLib.Kernel.PlaneParallel
public import NonLocalLib.Kernel.Angular
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An absolute first moment along each chord of the ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module

theorem first_moment {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in Ioo (-r) r, |t|) = r^2 := by
  have hi := (continuous_abs (G:=ℝ)).intervalIntegrable (μ:=volume)
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-r) 0) (hi 0 r)]
  have ha : (∫ t in (-r)..0, |t|) = ∫ t in (-r)..0, -t := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : -r ≤ 0)] at hx
    exact abs_of_nonpos hx.2
  have hb : (∫ t in (0:ℝ)..r, |t|) = ∫ t in (0:ℝ)..r, t := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hr] at hx
    exact abs_of_nonneg hx.1
  rw [ha,hb,intervalIntegral.integral_neg,integral_id,integral_id]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem squared_distance (he : ‖e‖ = 1) (z : Screen e) (t : ℝ) :
    ‖point e z t‖^2 = ‖z‖^2+t^2 := by
  rw [point,norm_add_sq_real,real_inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property,norm_smul,he,
    Real.norm_eq_abs,mul_one,sq_abs,mul_zero,mul_zero,add_zero]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ball_chord (he : ‖e‖ = 1) (z : Screen e) :
    chord (ball (0:E) 1) e z =
    Ioo (-Real.sqrt (1-‖z‖^2)) (Real.sqrt (1-‖z‖^2)) := by
  ext t
  rw [chord,mem_preimage,mem_ball,dist_zero_right,mem_Ioo,← abs_lt,
    Real.lt_sqrt (abs_nonneg _),sq_abs]
  have h := squared_distance he z t
  constructor <;> intro ht <;> nlinarith only [h,ht,norm_nonneg (point e z t)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem moment_chord (he : ‖e‖ = 1) (z : Screen e) :
    (∫ t : ℝ, (ball (0:E) 1).indicator (fun x => |⟪e,x⟫|) (point e z t)) =
      (ball (0:Screen e) 1).indicator (fun y => 1-‖y‖^2) z := by
  have h (t : ℝ) : (ball (0:E) 1).indicator (fun x => |⟪e,x⟫|) (point e z t) =
      (chord (ball (0:E) 1) e z).indicator (fun t => |t|) t := by
    by_cases ht : point e z t ∈ ball (0:E) 1
    · rw [indicator_of_mem ht,indicator_of_mem (show t ∈ chord (ball (0:E) 1) e z from ht),height he]
    rw [indicator_of_notMem ht,indicator_of_notMem (show t ∉ chord (ball (0:E) 1) e z from ht)]
  simp_rw [h,ball_chord he]
  rw [integral_indicator measurableSet_Ioo,first_moment (Real.sqrt_nonneg _)]
  by_cases hz : z ∈ ball (0:Screen e) 1
  · rw [indicator_of_mem hz]
    rw [mem_ball,dist_zero_right] at hz
    exact Real.sq_sqrt (by nlinarith [norm_nonneg z])
  rw [indicator_of_notMem hz]
  rw [mem_ball,dist_zero_right,not_lt] at hz
  rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith : 1-‖z‖^2 ≤ 0),zero_pow (by decide)]

#print axioms first_moment
#print axioms squared_distance
#print axioms ball_chord
#print axioms moment_chord

end NonLocalLib.Kernel.Slicing
