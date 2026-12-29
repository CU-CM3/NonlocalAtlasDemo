module
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact interior tests determine finite Borel measures on the open region
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {U : Set X} {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem restrict_from_tests (hu : IsOpen U)
    (he : ∀ φ : X → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν) :
    μ.restrict U = ν.restrict U := by
  let ρ := μ + ν
  have hμ : μ ≪ ρ := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le)
  have hν : ν ≪ ρ := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_left bot_le)
  let a := fun x => (μ.rnDeriv ρ x).toReal
  let b := fun x => (ν.rnDeriv ρ x).toReal
  have ha : Integrable a ρ := Measure.integrable_toReal_rnDeriv
  have hb : Integrable b ρ := Measure.integrable_toReal_rnDeriv
  have hz : ∀ᵐ x ∂ρ, x ∈ U → a x - b x = 0 := by
    apply hu.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f:=fun x => a x - b x) (ha.sub hb).integrableOn.locallyIntegrableOn
    intro φ hf hc hs
    have pa := (integrable_toReal_rnDeriv_mul_iff hμ).mpr
      (hf.continuous.integrable_of_hasCompactSupport hc)
    have pb := (integrable_toReal_rnDeriv_mul_iff hν).mpr
      (hf.continuous.integrable_of_hasCompactSupport hc)
    simp only [smul_eq_mul,mul_comm (φ _),sub_mul,a,b]
    rw [integral_sub pa pb,integral_toReal_rnDeriv_mul hμ,
      integral_toReal_rnDeriv_mul hν,he φ (hf.of_le (by simp)) hc hs,sub_self]
  apply Measure.ext
  intro A hA
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
  change μ.real (A ∩ U) = ν.real (A ∩ U)
  rw [← Measure.setIntegral_toReal_rnDeriv hμ,← Measure.setIntegral_toReal_rnDeriv hν]
  apply setIntegral_congr_ae (hA.inter hu.measurableSet)
  filter_upwards [hz] with x h hx
  exact sub_eq_zero.mp (h hx.2)

theorem finite_test_ext (hu : IsOpen U) (hm : μ Uᶜ = 0) (hn : ν Uᶜ = 0)
    (he : ∀ φ : X → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν) : μ = ν := by
  have h : ∀ᵐ x ∂μ, x ∈ U := ae_iff.mpr hm
  have k : ∀ᵐ x ∂ν, x ∈ U := ae_iff.mpr hn
  have hh := restrict_from_tests hu he
  rwa [Measure.restrict_eq_self_of_ae_mem h,Measure.restrict_eq_self_of_ae_mem k] at hh

#print axioms restrict_from_tests
#print axioms finite_test_ext

end NonLocalLib.Kernel.Slicing
