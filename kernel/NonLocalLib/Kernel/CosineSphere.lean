module
public import NonLocalLib.Kernel.CosineChord
public import NonLocalLib.Kernel.CosineMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical absolute normal moment with its Euclidean constant
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module

def observable (e : E) (x : E) := (ball (0:E) 1).indicator (fun y => |⟪e,y⟫|) x

theorem observable_integrable (e : E) : Integrable (observable e) volume := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  have hc : Continuous (fun y : E => |⟪e,y⟫|) := by fun_prop
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall

theorem chord_value (he : ‖e‖ = 1) [Nontrivial (Screen e)] :
    (∫ x, observable e x) =
      2 * volume.real (ball (0:Screen e) 1) / ((finrank ℝ E:ℝ)+1) := by
  rw [split_integral he (observable_integrable e)]
  unfold observable
  simp_rw [moment_chord he]
  rw [integral_indicator measurableSet_ball,chord_ball,← dim_screen he,Nat.cast_add,Nat.cast_one]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem observable_ray (e : E) (z : sphere (0:E) 1) (r : ℝ) (hr : 0 < r) :
    observable e (r • z.val) = (if r < 1 then r^1 else 0) * |⟪e,z.val⟫| := by
  have hz := mem_sphere_zero_iff_norm.mp z.property
  have heq : r • z.val ∈ ball (0:E) 1 ↔ r < 1 := by
    rw [mem_ball,dist_zero_right,norm_smul,hz,mul_one,Real.norm_of_nonneg hr.le]
  by_cases h : r < 1
  · rw [observable,indicator_of_mem (heq.mpr h),real_inner_smul_right,abs_mul,abs_of_pos hr,
      ite_eq_left h,pow_one]
  rw [observable,indicator_of_notMem (mt heq.mp h),ite_eq_right h,zero_mul]

theorem polar_value [Nontrivial E] (e : E) :
    (∫ x, observable e x) =
      (∫ z : sphere (0:E) 1, |⟪e,z.val⟫| ∂(volume : Measure E).toSphere) /
        ((finrank ℝ E:ℝ)+1) := by
  have hn : finrank ℝ E - 1 + 1 = finrank ℝ E :=
    Nat.sub_add_cancel (show 1 ≤ finrank ℝ E from finrank_pos)
  rw [NonLocalLib.Kernel.Angular.polar volume _ (observable_integrable e),div_eq_inv_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have hv := cutoff_pow (finrank ℝ E-1) 1
  rw [hn] at hv
  rw [← hv,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [observable_ray e z r hr,mul_assoc]

/-- The cosine integral equals twice the volume of the transverse
unit ball. The measure on the sphere is the polar measure. -/
theorem spherical_cosine (hd : 2 ≤ finrank ℝ E) (he : ‖e‖ = 1) :
    (∫ z : sphere (0:E) 1, |⟪e,z.val⟫| ∂(volume : Measure E).toSphere) =
      2 * volume.real (ball (0:Screen e) 1) := by
  have hn := dim_screen he
  let : Nontrivial E := finrank_pos_iff.mp (by omega : 0 < finrank ℝ E)
  let : Nontrivial (Screen e) := finrank_pos_iff.mp (by omega : 0 < finrank ℝ (Screen e))
  exact (div_left_inj₀ (by positivity : (finrank ℝ E:ℝ)+1 ≠ 0)).mp
    ((polar_value e).symm.trans (chord_value he))

#print axioms observable_integrable
#print axioms chord_value
#print axioms observable_ray
#print axioms polar_value
#print axioms spherical_cosine

end NonLocalLib.Kernel.Slicing
