module
public import NonLocalLib.Application.P18WholeGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Physical jump set, weak density and fracture cost with unscaled Hausdorff length
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ}

open NonLocalLib.Application.P18.Sections
variable {z : SliceField D ℝ} {G : Body 2 → Body 2}

def cracks (D : Set (Body 2)) (v : State) := {x ∈ D | jump v x}

def fractureState (D : Set (Body 2)) (v : State) (a β : ℝ) (W : ℝ → ℝ) (C : ℝ) : Prop :=
  (∀ᵐ y ∂volume.restrict Dᶜ, v y = 0) ∧
  arcCover (cracks D v) ∧ Measure.hausdorffMeasure 1 (cracks D v) < ∞ ∧
    ∃ G : Body 2 → Body 2, MemLp G 2 (volume.restrict D) ∧
      (∀ᵐ x ∂volume.restrict D, firstOrder v x (G x)) ∧
      Real.pi * a * radialMass 2 W * (∫ x in D, ‖G x‖^2) +
        2 * Real.pi * β * radialMass 2 W *
          (Measure.hausdorffMeasure 1).real (cracks D v) ≤ C

theorem whole_energy (ho : IsOpen D) (h : atTime D (⇑z) a β W K) :
    fractureState D (whole ho z) a β W K := by
  obtain ⟨ha,s,_,hg,h2,hf,hc⟩ := h
  have hj : cracks D (whole ho z) = genuineJump D (⇑z) := (whole_jumps ho z).symm
  rw [fractureState,hj,← surface_one]
  exact ⟨whole_zero ho z,ha,hf,s.grad,h2,whole_first ho hg,hc⟩

#print axioms whole_energy

end NonLocalLib.Application.P18.ScalarSections
