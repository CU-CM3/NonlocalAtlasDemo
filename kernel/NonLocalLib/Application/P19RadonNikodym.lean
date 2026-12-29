module
public import NonLocalLib.Application.P19CommonCarrier
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Extract the actual volume density outside the sectional carrier
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}

variable {h : BD U w}

/-- The coefficient of the absolutely continuous part outside J.
No strain is supplied to this construction. -/
def bulkCoeff (h : BD U w) (J : Set (Body d)) (p q : Body d) :=
  SignedMeasure.rnDeriv ((h.entry p q).restrict Jᶜ) volume

theorem bulk_integrable (h : BD U w) (J : Set (Body d)) (p q : Body d) :
    Integrable (bulkCoeff h J p q) volume :=
  SignedMeasure.integrable_rnDeriv _ _

theorem Concentrated.volume_part (hc : Concentrated h J)
    (hj : MeasurableSet J) (p q : Body d) :
    volume.withDensityᵥ (bulkCoeff h J p q) = (h.entry p q).restrict Jᶜ := by
  apply SignedMeasure.withDensityᵥ_rnDeriv_eq
  apply VectorMeasure.AbsolutelyContinuous.mk
  intro A hA hz
  rw [Measure.toENNRealVectorMeasure_apply,ite_eq_left hA] at hz
  rw [VectorMeasure.restrict_apply _ hj.compl hA]
  have ht := hc p q (A ∩ Jᶜ) (hA.inter hj.compl)
    (measure_mono_null inter_subset_left hz)
    (Disjoint.mono_left inter_subset_right disjoint_compl_left)
  rw [SignedMeasure.totalVariation_eq_variation,VectorMeasure.variation_apply_eq_zero
    (hA.inter hj.compl)] at ht
  exact ht _ (Subset.refl _) (hA.inter hj.compl)

theorem Concentrated.coeff_on (hc : Concentrated h J)
    (hj : MeasurableSet J) (p q : Body d) (hA : MeasurableSet A) :
    (∫ x in A, bulkCoeff h J p q x) = h.entry p q (A ∩ Jᶜ) := by
  rw [← withDensityᵥ_apply (bulk_integrable h J p q) hA,
    hc.volume_part hj,VectorMeasure.restrict_apply _ hj.compl hA]

theorem bulk_symm (h : BD U w) (ho : IsOpen U)
    (J : Set (Body d)) (p q : Body d) :
    bulkCoeff h J p q = bulkCoeff h J q p := by
  rw [bulkCoeff,bulkCoeff,h.symm ho]

#print axioms bulk_integrable
#print axioms Concentrated.volume_part
#print axioms Concentrated.coeff_on
#print axioms bulk_symm

end NonLocalLib.Application.P19.BoundedDeformation
