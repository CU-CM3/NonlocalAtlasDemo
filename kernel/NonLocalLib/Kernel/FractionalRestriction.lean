module

public import NonLocalLib.Kernel.FractionalObservation
public import NonLocalLib.Kernel.SobolevTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Observation on an open subset

Orthogonal projection represents restriction to the dual of the test
closure with its induced norm. All exterior test values are preserved.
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

/-- Restricted dual observation in H⁻ˢ(W). -/
def observe (s : ℝ) (W : Set E) : Data E →L[ℂ] space s W :=
  (space s W).orthogonalProjectionOnto.comp (laplace s)

def fromTrial (s : ℝ) (U W : Set E) : space s U →L[ℝ] space s W :=
  ((observe s W).comp (space s U).subtypeL).restrictScalars ℝ

theorem eval_observe (s : ℝ) (u : Data E) {φ : 𝓢(E,ℂ)} (hφ : Test W φ) :
    realize (-s) (observe s W u) φ = realize (-s) (laplace s u) φ := by
  let t : space s W := ⟨_,test_mem s (conjugate_test hφ)⟩
  have he := (space s W).inner_orthogonalProjectionOnto_eq_of_mem_left t (laplace s u)
  rw [← conjugate_twice φ,realize_neg_eval,realize_neg_eval]
  exact he

theorem trial_inner (s : ℝ) (u : Data E) (v : space s W) :
    inner ℂ v (observe s W u) = inner ℂ (v : Data E) (laplace s u) :=
  (space s W).inner_orthogonalProjectionOnto_eq_of_mem_left v (laplace s u)

theorem observed_zero {u : Data E} (h : observe s W u = 0)
    {φ : 𝓢(E,ℂ)} (hφ : Test W φ) : realize (-s) (laplace s u) φ = 0 := by
  rw [← eval_observe s u hφ,h,Submodule.coe_zero,← eval_apply,map_zero]

#print axioms trial_inner
#print axioms observed_zero

end NonLocalLib.Kernel.FractionalObservation
