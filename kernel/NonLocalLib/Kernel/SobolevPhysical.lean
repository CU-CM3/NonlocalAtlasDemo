module

public import NonLocalLib.Kernel.SobolevResolvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Passage from the projected equation to distributional tests

Recover the sign and the action on physical test functions directly.
Nonresonance can thus be imposed on distributional solutions.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Kernel.FractionalObservation
open RadialDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {U W : Set E}

open scoped Classical

theorem test_load (hs : 0 ≤ s) (g : Data E) (φ : 𝓢(E,ℂ)) :
    inner ℂ (field s (testData s (conjugateTest φ))) g =
      Lp.toTemperedDistribution g φ := by
  rw [field_test hs,L2.inner_def,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(conjugateTest φ).coeFn_toLp (p:=2) two_ne_zero volume] with x hx
  rw [hx,RCLike.inner_apply,conjugateTest_apply,starRingEnd_self_apply,
    smul_eq_mul,mul_comm]

theorem test_equation (hs : 0 ≤ s) (ho : MeasurableSet U)
    {Q : Data E →L[ℂ] Data E} {u : Data E} (he : interior s U Q u = 0)
    {φ : 𝓢(E,ℂ)} (hφ : Test U φ) :
    Lp.toTemperedDistribution (Q (restrictField s U u)) φ =
      -realize (-s) (laplace s u) φ := by
  let w : space s U := ⟨_,test_mem s (conjugate_test hφ)⟩
  have h := weak_equation s U Q u w
  rw [he,inner_zero_right,inside hs ho] at h
  have hv := realize_neg_eval s (laplace s u) (conjugateTest φ)
  rw [conjugate_twice] at hv
  rw [← test_load hs,hv,eq_neg_iff_add_eq_zero,add_comm]
  exact h.symm

theorem solvable_by_tests (hs : 0 < s) (hl : s < 1)
    (ho : MeasurableSet U) (hu : volume U ≠ ∞) {Q : Data E →L[ℂ] Data E}
    (unique : ∀ u : space s U, (∀ φ : 𝓢(E,ℂ), Test U φ →
      Lp.toTemperedDistribution (Q (field s u)) φ =
        -realize (-s) (laplace s u) φ) → u = 0) :
    Function.Bijective (dirichlet s U Q) := by
  apply solvable hs hl ho hu
  intro w hw
  apply unique w
  intro φ hφ
  rw [← inside hs.le ho w]
  exact test_equation (u := w) (Q := Q) hs.le ho hw hφ

#print axioms test_equation
#print axioms solvable_by_tests

end NonLocalLib.Kernel.FractionalObservation
