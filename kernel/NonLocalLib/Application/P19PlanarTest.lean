module
public import NonLocalLib.Application.P19FlatDerivative
public import NonLocalLib.Application.P19DiskArea
public import NonLocalLib.Kernel.Orientation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The slicing formula on a nonzero, purely singular deformation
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

variable {n v : E}

/-- A nonzero jump across the equator of the open ball, with vanishing
bulk strain. The weak derivative and the traces have both been computed. -/
theorem cut_sbd (hd : finrank ℝ E = k+1) (hn : ‖n‖ = 1) (hv : v ≠ 0) :
    SBD k (ball 0 1) (cut n v) := by
  refine ⟨⟨isOpen_ball,?_,fun _ => 0,?_,disk (ball 0 1) n,fun _ => n,fun _ => v,
    inter_subset_left,(flat_chart measurableSet_ball hn).oriented measurable_const k,?_,
    measurable_const,?_,?_,?_⟩⟩
  · exact (integrableOn_const measure_ball_lt_top.ne).indicator (positive_measurable n)
  · exact integrableOn_const measure_ball_lt_top.ne
  · rw [flat_jumps _ hn hv]
  · intro x hx
    exact ⟨v,0,hv,(flat_traces hx.2 v).1,(flat_traces hx.2 v).2,(sub_zero v).symm⟩
  · exact integrableOn_const (by rw [disk_area hd hn]; exact ENNReal.ofReal_ne_top)
  intro e he φ hφ hc hs
  simpa using flat_weak v hd hn he measurableSet_ball hφ hc hs

/-- The line integral gives the area of a full unit k-ball for every
nonzero jump vector, including a jump tangent to the crack. -/
theorem cut_calibration (hd : finrank ℝ E = k+1) (hk : 0 < k)
    (hn : ‖n‖ = 1) (hv : v ≠ 0) :
    jumpMeasure k (ball 0 1) univ (displacementJumps (ball 0 1) (cut n v)) =
      ENNReal.ofReal (omega k) ∧ 0 < ENNReal.ofReal (omega k) := by
  rw [integral_geometric_measure hd hk (cut_sbd hd hn hv) univ MeasurableSet.univ,univ_inter,
    flat_jumps _ hn hv,disk_area hd hn]
  exact ⟨rfl,ENNReal.ofReal_pos.mpr (omega_pos k)⟩

#print axioms cut_sbd
#print axioms cut_calibration

end NonLocalLib.Application.P19.IntegralGeometry
