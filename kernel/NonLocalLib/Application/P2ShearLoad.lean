module

public import NonLocalLib.Application.P2ShearObstruction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 · The shear has an absolutely integrable applied load

Although the power is not absolutely integrable on the cylinder, the
total variation in space of each applied load is at most six.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Slab

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction Function

open NonLocalLib.Kernel.ConcentratingShear NonLocalLib.Kernel.UnitBox
open NonLocalLib.Application.P2.Body

theorem speed_estimate {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    |accel t z| ≤ 3/t * speed t z := by
  have h₁ : |z-t^2| ≤ z+t^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t]
  have he : 3/t * speed t z = 12*z*t^2*(z+t^2)/(z+t^2)^4 := by
    unfold speed
    field_simp
    ring
  rw [he,accel,abs_div,abs_of_pos (by positivity : 0 < (z+t^2)^4),abs_mul,
    abs_of_pos (by positivity : 0 < 12*z*t^2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
    (by positivity)) (by positivity)

theorem load_bound {t : ℝ} (ht : 0 < t) : (∫ x, ‖loading t x‖ ∂μ) ≤ 6 := by
  have hm := (project (0 : Fin 3)).integrable_comp_of_integrable
    (((continuous_slices t).2.1.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
      Ioc_subset_Icc_self)
  calc
    _ ≤ ∫ x, 3/t * speed t (x 0) ∂μ := by
      apply integral_mono_ae ((square_loading t).integrable (by norm_num)).norm
        (hm.const_mul _)
      filter_upwards [cube_ae] with x hx
      simpa [loading,norm_smul] using speed_estimate ht (coord hx 0).1
    _ = 3/t * meanSpeed t := by
      rw [integral_const_mul, ← integral_speed,← integrate (0 : Fin 3)
        (continuous_slices t).2.1]
      rfl
    _ ≤ 6 := by
      rw [meanSpeed, show 3/t * (2*t / (1+t^2)^2) = 6 / (1+t^2)^2 by field_simp; ring]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg t, sq_nonneg (t^2)]

theorem measurable_loading : StronglyMeasurable (uncurry loading) := by
  have hm : Measurable (fun p : ℝ × Vec3 => accel p.1 (p.2 0)) := by
    unfold accel
    fun_prop
  exact (hm.smul measurable_const).stronglyMeasurable

theorem loads (T : ℝ) :
    Integrable (uncurry loading) ((volume.restrict (Ioc 0 T)).prod μ) := by
  apply (integrable_prod_iff measurable_loading.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun t => (square_loading t).integrable (by norm_num),?_⟩
  refine (integrable_const (6:ℝ)).mono'
    measurable_loading.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact load_bound ht.1

end NonLocalLib.Application.P2.Slab
