module

public import NonLocalLib.Kernel.RadialPairing
public import NonLocalLib.Kernel.RadialExtension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Testing a tempered distribution in a Sobolev norm

The same constant controls the distribution on Schwartz tests of order t
and its representing field at order −t. The proof extends a bounded
functional by density and uses the complex Riesz representation theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap ComplexConjugate

namespace NonLocalLib.Kernel.RadialDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def testLinear (t : ℝ) : 𝓢(E, ℂ) →ₗ[ℂ] Data E :=
  ((SchwartzMap.toLpCLM ℂ ℂ 2 volume) ∘L
    (SchwartzMap.smulLeftCLM ℂ (fun ξ : E => (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ))) ∘L
      fourierCLM ℂ 𝓢(E, ℂ)).toLinearMap

/-- Conjugate twice so that the resulting functional is complex linear. -/
def testFunctional (T : 𝓢'(E, ℂ)) : 𝓢(E, ℂ) →ₗ[ℂ] ℂ where
  toFun φ := conj (T (conjugateTest φ))
  map_add' φ ψ := by
    have he : conjugateTest (φ + ψ) = conjugateTest φ + conjugateTest ψ := by
      ext x
      simp [conjugateTest_apply]
    rw [he, map_add, map_add]
  map_smul' c φ := by
    have he : conjugateTest (c • φ) = conj c • conjugateTest φ := by
      ext x
      simp [conjugateTest_apply]
    rw [he, map_smul]
    simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem conjugateTest_twice (φ : 𝓢(E, ℂ)) : conjugateTest (conjugateTest φ) = φ := by
  ext x
  simp [conjugateTest_apply]

/-- Exact norm comparison, including the converse for arbitrary distributions. -/
theorem bounded_test_iff (t : ℝ) (T : 𝓢'(E, ℂ)) {C : ℝ} (hc : 0 ≤ C) :
    (∀ φ : 𝓢(E, ℂ), ‖T (conjugateTest φ)‖ ≤ C * ‖testData t φ‖) ↔
      ∃ w : Data E, ‖w‖ ≤ C ∧ realize (-t) w = T := by
  constructor
  · intro h
    have hd : DenseRange (testLinear (E := E) t) := testData_dense t
    have hn (φ : 𝓢(E, ℂ)) : ‖testFunctional T φ‖ ≤ C * ‖testLinear t φ‖ := by
      change ‖conj (T (conjugateTest φ))‖ ≤ C * ‖testData t φ‖
      rw [Complex.norm_conj]
      exact h φ
    let L := (testFunctional T).extendOfNorm (testLinear t)
    let w := (InnerProductSpace.toDual ℂ (Data E)).symm L
    refine ⟨w, ?_, ?_⟩
    · rw [show ‖w‖ = ‖L‖ from (InnerProductSpace.toDual ℂ (Data E)).symm.norm_map L]
      exact LinearMap.opNorm_extendOfNorm_le hd hc hn
    · have ht (φ : 𝓢(E, ℂ)) : inner ℂ w (testData t φ) = conj (T (conjugateTest φ)) := by
        unfold w
        rw [InnerProductSpace.toDual_symm_apply]
        exact LinearMap.extendOfNorm_eq hd ⟨C, hn⟩ φ
      ext φ
      rw [← conjugateTest_twice φ, realize_neg_eval, ← inner_conj_symm, ht, starRingEnd_self_apply]
  · rintro ⟨w, hw, rfl⟩ φ
    rw [realize_neg_eval]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem mem_iff_test_bound (t : ℝ) (T : 𝓢'(E, ℂ)) :
    MemSobolev (-t) 2 T ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓢(E, ℂ), ‖T (conjugateTest φ)‖ ≤ C * ‖testData t φ‖ := by
  constructor
  · intro h
    obtain ⟨w, rfl⟩ := exists_data h
    exact ⟨‖w‖, norm_nonneg _, (bounded_test_iff t _ (norm_nonneg _)).mpr ⟨w, le_rfl, rfl⟩⟩
  · rintro ⟨C, hc, h⟩
    obtain ⟨w, _, rfl⟩ := (bounded_test_iff t T hc).mp h
    exact mem_realize _ _

end NonLocalLib.Kernel.RadialDerivative
