module

public import NonLocalLib.Application.E4GainPatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Integral estimates that retain integrability
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {f g : X → ℝ} {w : Y → ℝ} {c A B : ℝ}
structure Mass (μ : Measure X) (f : X → ℝ) (A : ℝ) : Prop where
  finite : Integrable f μ
  bound : (∫ x, f x ∂μ) ≤ A

theorem Mass.raise (h : Mass μ f A) (hle : A ≤ B) : Mass μ f B :=
  ⟨h.finite,h.bound.trans hle⟩

theorem Mass.replace (h : Mass μ f A) (he : f =ᵐ[μ] g) : Mass μ g A :=
  ⟨h.finite.congr he, (integral_congr_ae he.symm).trans_le h.bound⟩

theorem Mass.smaller (h : Mass μ f A) (hm : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hle : ∀ᵐ x ∂μ, g x ≤ f x) : Mass μ g A := by
  have hi := h.finite.mono_nonneg hm.aestronglyMeasurable (Eventually.of_forall hn) hle
  exact ⟨hi,(integral_mono_ae hi h.finite hle).trans h.bound⟩

theorem Mass.add (h : Mass μ f A) (h' : Mass μ g B) : Mass μ (fun x => f x+g x) (A+B) :=
  ⟨h.finite.add h'.finite,(integral_add h.finite h'.finite).trans_le (add_le_add h.bound h'.bound)⟩

theorem Mass.scale (h : Mass μ f A) (hc : 0 ≤ c) : Mass μ (fun x => c*f x) (c*A) :=
  ⟨h.finite.const_mul _, (integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left h.bound hc)⟩

theorem Mass.prod [SFinite μ] [SFinite ν] (h : Mass μ f A) (h' : Mass ν w B)
    (hf : ∀ x, 0 ≤ f x) (hw : ∀ y, 0 ≤ w y) :
    Mass (μ.prod ν) (fun z => f z.1*w z.2) (A*B) := by
  refine ⟨h.finite.mul_prod h'.finite,?_⟩
  rw [integral_prod_mul]
  exact mul_le_mul h.bound h'.bound (integral_nonneg hw) ((integral_nonneg hf).trans h.bound)

theorem Mass.subset {S T : Set X} (h : Mass (μ.restrict T) f A)
    (hf : ∀ x, 0 ≤ f x) (hst : S ⊆ T) : Mass (μ.restrict S) f A := by
  exact ⟨h.finite.mono_measure (Measure.restrict_mono hst le_rfl),(setIntegral_mono_set h.finite
    (Eventually.of_forall hf) (Eventually.of_forall hst)).trans h.bound⟩

theorem Mass.pull {T : X → Y} (h : Mass ν w A) (he : MeasurePreserving T μ ν)
    (hm : Measurable w) : Mass μ (fun x => w (T x)) A := by
  refine ⟨(he.integrable_comp h.finite.aestronglyMeasurable).mpr h.finite,?_⟩
  rw [← he.map_eq] at h
  exact (integral_map he.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans_le h.bound

end NonLocalLib.Application.E4.Gain
