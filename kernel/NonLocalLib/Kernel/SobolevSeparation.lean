module

public import NonLocalLib.Kernel.BesselEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Disjoint test spaces and support

Vanishing as a distribution on the open test set gives orthogonality
in the physical L² pairing. A field in the test closure with this
property must vanish, without a boundary regularity hypothesis.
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

theorem inner_field_test (hs : 0 ≤ s) (u : Data E) (φ : 𝓢(E,ℂ)) :
    inner ℂ (field s (testData s φ)) (field s u) = realize s u (conjugateTest φ) := by
  rw [field_test hs,← field_weak hs u,Lp.toTemperedDistribution_apply,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [φ.coeFn_toLp (p:=2) two_ne_zero volume] with x hx
  rw [hx,RCLike.inner_apply,conjugateTest_apply,smul_eq_mul]
  exact mul_comm _ _

theorem field_pair_zero (hs : 0 ≤ s) {v : Data E}
    (hz : ∀ φ : 𝓢(E,ℂ), Test U φ → realize s v φ = 0)
    (u : space s U) : inner ℂ (field s v) (field s u) = 0 := by
  let L := (innerSL ℂ (field s v)).comp (field s)
  suffices space s U ≤ L.ker from this u.property
  apply Submodule.topologicalClosure_minimal _ _ L.isClosed_ker
  rw [Submodule.span_le]
  rintro x ⟨φ,hφ,rfl⟩
  change inner ℂ (field s v) (field s (testData s φ)) = 0
  rw [← inner_conj_symm,inner_field_test hs,hz _ (conjugate_test hφ),map_zero]

theorem zero_on_trial (hs : 0 ≤ s) {v : Data E}
    (hv : v ∈ space s U)
    (hz : ∀ φ : 𝓢(E,ℂ), Test U φ → realize s v φ = 0) : v = 0 := by
  have he := field_pair_zero hs hz ⟨v,hv⟩
  apply field_injective hs
  rw [map_zero]
  exact inner_self_eq_zero.mp he

theorem separate (hs : 0 ≤ s) (hd : Disjoint U W) {v : Data E}
    (hu : v ∈ space s U) (hw : v ∈ space s W) : v = 0 :=
  zero_on_trial hs hw fun _ hφ => supported hd ⟨v,hu⟩ hφ

#print axioms separate

end NonLocalLib.Kernel.FractionalObservation
