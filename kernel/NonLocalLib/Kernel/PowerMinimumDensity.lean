module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumIntegral
public import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite convex densities with two-sided p-growth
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


abbrev Vector (μ : Measure Y) (p : ℝ) (E : Type*) [NormedAddCommGroup E] :=
  Lp E (ENNReal.ofReal p) μ

structure Density (μ : Measure Y) (p : ℝ) (F : Y → E → ℝ) : Prop where
  meas : Measurable (Function.uncurry F)
  convex : ∀ᵐ x ∂μ, ConvexOn ℝ Set.univ (F x)
  growth : ∃ (a b : ℝ) (l h : Y → ℝ), 0 < a ∧ 0 < b ∧ Integrable l μ ∧ Integrable h μ ∧
    ∀ᵐ x ∂μ, ∀ z, a*‖z‖^p+l x ≤ F x z ∧ F x z ≤ b*‖z‖^p+h x

def value (F : Y → E → ℝ) (u : Vector μ p E) := ∫ x, F x (u x) ∂μ

variable (hF : Density μ p F)
include hF

theorem finite (hp : 0 < p) (u : Vector μ p E) : Integrable (fun x => F x (u x)) μ := by
  obtain ⟨a,b,l,h,_,_,hl,hh,he⟩ := hF.growth
  have hm : Measurable (fun x => F x (u x)) :=
    hF.meas.comp (measurable_id.prodMk (Lp.stronglyMeasurable u).measurable)
  refine integrable_of_le_of_le hm.aestronglyMeasurable ?_ ?_
    (((power_mem hp u).const_mul a).add hl) (((power_mem hp u).const_mul b).add hh)
  · filter_upwards [he] with x hx
    exact (hx _).1
  · filter_upwards [he] with x hx
    exact (hx _).2

theorem lower (hp : 0 < p) :
    ∃ a d : ℝ, 0 < a ∧ ∀ u : Vector μ p E, a * ‖u‖^p + d ≤ value F u := by
  obtain ⟨a,_,l,_,ha,_,hl,_,he⟩ := hF.growth
  refine ⟨a,∫ x, l x ∂μ,ha,fun u => ?_⟩
  rw [← power_eq hp u,← integral_const_mul,← integral_add ((power_mem hp u).const_mul _) hl]
  exact integral_mono_ae (((power_mem hp u).const_mul a).add hl) (finite hF hp u)
    (he.mono fun _ h => (h _).1)

end NonLocalLib.Kernel.PowerMinimum
