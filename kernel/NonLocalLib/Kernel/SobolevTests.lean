module

public import NonLocalLib.Kernel.RadialPairing
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Trial spaces in Bessel coordinates

Use the closed span of smooth functions compactly supported in the
open set. Support in its closure follows by testing the defining limit
against an exterior smooth function. The reverse inclusion is not needed.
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

def Test (U : Set E) (φ : 𝓢(E,ℂ)) :=
  HasCompactSupport (φ : E → ℂ) ∧ tsupport φ ⊆ U

def space (s : ℝ) (U : Set E) : Submodule ℂ (Data E) :=
  (Submodule.span ℂ {x | ∃ φ : 𝓢(E,ℂ), Test U φ ∧ testData s φ = x}).topologicalClosure

instance complete (s : ℝ) (U : Set E) : CompleteSpace (space s U) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem test_mem (s : ℝ) {φ : 𝓢(E,ℂ)} (h : Test U φ) :
    testData s φ ∈ space s U :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ,h,rfl⟩)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem conjugate_test {φ : 𝓢(E,ℂ)} (h : Test U φ) :
    Test U (conjugateTest φ) := by
  have h' : tsupport (conjugateTest φ) = tsupport φ := by
    unfold tsupport
    congr 1
    ext x
    simp [Function.mem_support,conjugateTest_apply]
  exact ⟨by rw [HasCompactSupport,h']; exact h.1,h' ▸ h.2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem conjugate_twice (φ : 𝓢(E,ℂ)) :
    conjugateTest (conjugateTest φ) = φ := by
  ext x
  simp [conjugateTest_apply]

def eval (s : ℝ) (φ : 𝓢(E,ℂ)) : Data E →L[ℂ] ℂ :=
  innerSL ℂ (testData (-s) (conjugateTest φ))

theorem eval_apply (s : ℝ) (φ : 𝓢(E,ℂ)) (u : Data E) :
    eval s φ u = realize s u φ := by
  have e := realize_neg_eval (-s) u (conjugateTest φ)
  rw [neg_neg,conjugate_twice] at e
  exact e.symm

theorem supported (h : Disjoint U W) (v : space s U)
    {φ : 𝓢(E,ℂ)} (hφ : Test W φ) : realize s v φ = 0 := by
  rw [← eval_apply]
  suffices space s U ≤ (eval s φ).ker from this v.property
  apply Submodule.topologicalClosure_minimal _ _ (eval s φ).isClosed_ker
  rw [Submodule.span_le]
  rintro x ⟨ψ,hψ,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker]
  change eval s φ (testData s ψ) = 0
  rw [eval_apply,realize_testData,SchwartzMap.coe_apply]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  by_cases hh : φ y = 0
  · simp [hh]
  have hw := hφ.2 (subset_tsupport _ hh)
  have h₀ : ψ y = 0 := by
    by_contra hv
    exact Set.disjoint_left.mp h (hψ.2 (subset_tsupport _ hv)) hw
  simp [h₀]

#print axioms supported

end NonLocalLib.Kernel.FractionalObservation
