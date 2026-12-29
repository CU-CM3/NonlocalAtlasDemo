module
public import NonLocalLib.Application.P19PlanarJump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Calibrating the area of the flat crack independently
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {k : ℕ} {D B J : Set E} {b : E → E}

variable {n : E}

theorem disk_area (hd : finrank ℝ E = k+1) (hn : ‖n‖ = 1) :
    surface k E (disk (ball 0 1) n) = ENNReal.ofReal (omega k) := by
  have hp : lift n 0 ⁻¹' ball (0:E) 1 = ball (0 : Screen n) 1 := by
    ext z
    simp [lift,point,mem_ball]
  have hk : finrank ℝ (Screen n) = k := by have := dim_screen hn; omega
  rw [disk,← Measure.restrict_apply measurableSet_ball,← level_surface hd hn,area,
    Measure.map_apply (cont_lift n 0).measurable measurableSet_ball,hp,← omega_eq hk,
    Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne]

omit [FiniteDimensional ℝ E] in
theorem flat_chart (hD : MeasurableSet D) (hn : ‖n‖ = 1) :
    Tangent (disk D n) (fun _ => n) := by
  refine ⟨disk_borel hD n,fun _ _ => hn,continuousOn_const,?_⟩
  intro x hx δ hδ
  refine ⟨univ,isOpen_univ,mem_univ x,?_⟩
  intro y hy z hz
  rw [inner_sub_right,show ⟪n,y⟫ = 0 from hy.2.2,show ⟪n,z⟫ = 0 from hz.2.2,
    sub_zero,abs_zero]
  exact mul_nonneg hδ.le dist_nonneg

#print axioms disk_area
#print axioms flat_chart

end NonLocalLib.Application.P19.IntegralGeometry
