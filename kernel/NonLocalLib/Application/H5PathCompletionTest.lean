module

public import NonLocalLib.Application.H5PathCompletionMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Conditional expectations after completion

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
Every event in the completed observation field agrees almost surely
with an original observed event. Equality of the corresponding set
integrals identifies the completed conditional expectation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal


variable {Ω : Type*} {m : MeasurableSpace Ω} [a : MeasurableSpace Ω]
    {P : Measure Ω} {x y : Ω → ℝ} {C : ℝ}

theorem complete_condition [IsFiniteMeasure P] (hm : m ≤ a)
    (hx : Measurable x) (hy : Measurable[m] y)
    (hb : ∀ p, |x p| ≤ C) (hc : ∀ p, |y p| ≤ C)
    (he : ∀ D, MeasurableSet[m] D → (∫ p in D, x p ∂P) = ∫ p in D, y p ∂P) :
    P.completion[x ∘ rawMap P | completedInfo P m] =ᵐ[P.completion] (y ∘ rawMap P) := by
  have : IsFiniteMeasure P.completion := ⟨measure_lt_top P univ⟩
  have h₀ := complete_le P hm
  have h₁ := observed_after_completion P hy
  have hi : Integrable (x ∘ rawMap P) P.completion :=
    (integrable_const C).mono' (hx.comp (rawMap_meas P)).aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hb _))
  have hj : Integrable (y ∘ rawMap P) P.completion :=
    (integrable_const C).mono' (h₁.mono h₀ le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hc _))
  refine (ae_eq_condExp_of_forall_setIntegral_eq h₀ hi (fun _ _ _ => hj.integrableOn)
    ?_ h₁.aestronglyMeasurable).symm
  rintro B ⟨D,hd,hD⟩ _
  have heq : B =ᵐ[P.completion] (rawMap P ⁻¹' D) := hD
  rw [Measure.restrict_congr_set heq,rawMap_integral P (hm _ hd) (hy.mono hm le_rfl),
    rawMap_integral P (hm _ hd) hx,he D hd]

#print axioms complete_condition

end NonLocalLib.Application.H5Path
