module
public import NonLocalLib.Kernel.SlicedIntegralBudget
public import NonLocalLib.Application.P18Initial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Fubini for one bond direction, including boundary exit costs
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ}

variable {F : Body 2 × Body 2 → ℝ≥0∞} {E : Body 2 → Body 2} {i : Body 2}

def through (E : Body 2 → Body 2) (i : Body 2) (z : Screen (E i)) := (i,z.val)

theorem integrate_section (he : ‖E i‖ = 1) (ho : IsOpen U) (hf : Measurable F) :
    AEMeasurable (fun z : Screen (E i) => sectionSum U E F (through E i z)) volume ∧
    (∫⁻ z : Screen (E i), sectionSum U E F (through E i z)) =
      ∫⁻ x in U, F (i,x) := by
  let G := U.indicator fun x => F (i,x)
  have hm : Measurable G := (hf.comp (measurable_const.prodMk measurable_id)).indicator ho.measurableSet
  have hh (z : Screen (E i)) : sectionSum U E F (through E i z) =
      ∫⁻ t, G (NonLocalLib.Kernel.Slicing.point (E i) z t) := by
    rw [sectionSum,← lintegral_indicator (window_open ho E _).measurableSet]
    rfl
  simp only [hh]
  rw [← lintegral_indicator ho.measurableSet]
  exact frame_lintegral he hm.aemeasurable

theorem integrate_exit (he : ‖E i‖ = 1) (K β : ℝ) :
    AEMeasurable (fun z : Screen (E i) => exitCost β K E (through E i z)) volume ∧
    (∫⁻ z : Screen (E i), exitCost β K E (through E i z)) =
      ENNReal.ofReal β * volume (ball (0:Body 2) (K+2)) := by
  rw [← setLIntegral_const]
  exact integrate_section (F := fun _ => ENNReal.ofReal β) he isOpen_ball measurable_const

#print axioms integrate_section
#print axioms integrate_exit

end NonLocalLib.Application.P18.ScalarSections
