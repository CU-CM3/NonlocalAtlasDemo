module

public import NonLocalLib.Application.G8VoidsAvoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging bounded random indicators without assuming any tail estimates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {P : Measure X} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {F : X → E → ℝ} {A : ℝ}

structure UnitKernel (F : X → E → ℝ) : Prop where
  meas : Measurable (Function.uncurry F)
  bounds : ∀ x y, F x y ∈ Icc 0 1

def average (μ : Measure E) (F : X → E → ℝ) (x : X) := ∫ y, F x y ∂μ

def flipMean (P : Measure X) (F : X → E → ℝ) (y : E) := ∫ x, F x y ∂P

theorem bounded_int {P : Measure X} [IsFiniteMeasure P] {f : X → ℝ}
    (hf : Measurable f) (h : ∀ x, f x ∈ Icc 0 1) : Integrable f P := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (h x).1]
  exact (h x).2

theorem bounded_avg {f : X → ℝ} (h : ∀ x, f x ∈ Icc 0 1) :
    (∫ x, f x ∂P) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun x => (h x).1,?_⟩
  by_cases hi : Integrable f P
  · apply (integral_mono hi (integrable_const (1:ℝ)) (fun x => (h x).2)).trans
    simp
  rw [integral_undef hi]
  exact zero_le_one

theorem UnitKernel.left (h : UnitKernel F) (y : E) : Measurable fun x => F x y :=
  h.meas.comp (measurable_id.prodMk measurable_const)

theorem UnitKernel.mean (h : UnitKernel F) (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (average μ F) :=
  h.meas.stronglyMeasurable.integral_prod_right.measurable

theorem UnitKernel.other (h : UnitKernel F) (P : Measure X) [IsProbabilityMeasure P] :
    Measurable (flipMean P F) :=
  h.meas.stronglyMeasurable.integral_prod_left.measurable

theorem UnitKernel.swap (h : UnitKernel F) (P : Measure X) (μ : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] :
    (∫ x, average μ F x ∂P) = ∫ y, flipMean P F y ∂μ :=
  integral_integral_swap (bounded_int h.meas (fun z => h.bounds z.1 z.2))

end NonLocalLib.Application.G8.Voids
