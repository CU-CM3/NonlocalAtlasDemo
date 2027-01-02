module

public import NonLocalLib.Kernel.BondVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Monotonicity on the full domain of a bond operator

The form domain is described by finite energy. Testing each operator
against the two original phases separately avoids any Sobolev embedding
or differentiability requirement for a nonlocal phase.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ViscousPhase

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase DissipativePrimitive

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {K : X → X → ℝ}

theorem monotone (hk : ∀ x y, 0 ≤ K x y) : MonotoneLaw (μ := μ) (Bonds K) := by
  intro u v b e hb he
  rw [(hb.gap he).2]
  exact form_pos hk _

theorem flat_law [IsFiniteMeasure μ] (K : X → X → ℝ) (r : ℝ) :
    Bonds K (Const μ r) 0 := by
  refine ⟨(integrable_zero _ _ _).congr (increments_zero K r _).symm,const_action K r,?_⟩
  intro v _
  refine ⟨(integrable_zero _ _ _).congr (increments_zero K r _).symm,?_⟩
  rw [form,integral_congr_ae (increments_zero K r _)]
  simp

end NonLocalLib.Kernel.ViscousPhase
