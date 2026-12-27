module

public import NonLocalLib.Application.E4GainMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Integrating nonnegative estimates over one variable
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {f g : X → ℝ} {w : Y → ℝ} {c A B : ℝ}
theorem Mass.cut {S : Set X} (hm : MeasurableSet S) :
    Mass μ (S.indicator f) A ↔ Mass (μ.restrict S) f A := by
  constructor
  · intro h
    exact ⟨(integrable_indicator_iff hm).mp h.finite,(integral_indicator hm).symm.trans_le h.bound⟩
  intro h
  exact ⟨(integrable_indicator_iff hm).mpr h.finite,(integral_indicator hm).trans_le h.bound⟩

theorem Mass.swapped [SFinite μ] [SFinite ν] {F : X × Y → ℝ} (h : Mass (μ.prod ν) F A) :
    Mass (ν.prod μ) (fun z => F z.swap) A :=
  ⟨h.finite.swap,(integral_prod_swap F).trans_le h.bound⟩

theorem Mass.slices [SFinite μ] [SFinite ν] {F : X × Y → ℝ}
    (h : Mass μ f A) (hm : Measurable F) (hf : ∀ z, 0 ≤ F z)
    (hw : ∀ᵐ x ∂μ, Mass ν (fun y => F (x,y)) (f x)) : Mass (μ.prod ν) F A := by
  have h₁ := h.smaller hm.stronglyMeasurable.integral_prod_right'.measurable
    (fun x => integral_nonneg (fun y => hf (x,y))) (hw.mono fun x hx => hx.bound)
  have hi : Integrable F (μ.prod ν) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨hw.mono (fun x hx => hx.finite),?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (hf _)]
    exact h₁.finite
  exact ⟨hi,(integral_prod F hi).trans_le h₁.bound⟩

theorem Mass.constant (μ : Measure X) [IsFiniteMeasure μ] (c : ℝ) :
    Mass μ (fun _ => c) (μ.real univ * c) := by
  exact ⟨integrable_const _,by rw [integral_const,smul_eq_mul]⟩

end NonLocalLib.Application.E4.Gain
