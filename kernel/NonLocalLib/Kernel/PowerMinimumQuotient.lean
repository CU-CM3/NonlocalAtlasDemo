module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumChord
public import NonLocalLib.Kernel.PowerMinimumSlope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integrable control of all the difference quotients by two fixed chords
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
variable {F : Y → E → ℝ}


def quotient (F : Y → E → ℝ) (u v : Vector μ p E) (i : ℕ) (x : Y) :=
  (step i)⁻¹ * (F x ((u + step i • v) x) - F x (u x))

def majorant (F : Y → E → ℝ) (u v : Vector μ p E) (x : Y) :=
  |F x ((u+v) x) - F x (u x)| + |F x ((u-v) x) - F x (u x)|

theorem control_quotients (hF : Density μ p F) (hp : 0 < p) (u v : Vector μ p E) :
    Integrable (majorant F u v) μ ∧
      ∀ i, Integrable (quotient F u v i) μ ∧
        (∀ᵐ x ∂μ, ‖quotient F u v i x‖ ≤ majorant F u v x) ∧
        (∫ x, quotient F u v i x ∂μ) =
          (step i)⁻¹ * (value F (u + step i • v) - value F u) := by
  have h := finite hF hp
  refine ⟨(((h (u+v)).sub (h u)).abs).add (((h (u-v)).sub (h u)).abs),fun i => ?_⟩
  refine ⟨((h _).sub (h u)).const_mul _,?_,?_⟩
  · filter_upwards [hF.convex,Lp.coeFn_add u (step i • v),Lp.coeFn_smul (step i) v,
      Lp.coeFn_add u v,Lp.coeFn_sub u v] with x hx he ha hb hc
    simp only [quotient,majorant,he,ha,hb,hc,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
    exact two_sided hx (step_pos i) (step_one i) _ _
  · unfold quotient value
    rw [integral_const_mul,integral_sub (h _) (h _)]

end NonLocalLib.Kernel.PowerMinimum
