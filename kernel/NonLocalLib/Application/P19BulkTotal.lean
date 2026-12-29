module
public import NonLocalLib.Application.P19Strain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Lebesgue decomposition of the actual tensor measure without any ambient trace input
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

theorem strain_product (h : BD U w) (J : Set (Body d)) (p q : Body d) :
    Integrable (fun x => ⟪strainFrom h J x p,q⟫) volume :=
  (Integrable.apply_continuousLinearMap (strain_integrable h J) p).inner_const q

theorem Concentrated.strain_measure (hc : Concentrated h J) (ho : IsOpen U)
    (hj : MeasurableSet J) (p q : Body d) :
    (h.entry p q).restrict Jᶜ =
      volume.withDensityᵥ (fun x => ⟪strainFrom h J x p,q⟫) := by
  apply VectorMeasure.ext
  intro A hA
  rw [VectorMeasure.restrict_apply _ hj.compl hA,
    withDensityᵥ_apply (strain_product h J _ _) hA,hc.strain_on ho hj p q hA]

-- claim: P19-t6-8@1
/-- The unmodified basis-slice hypotheses alone give an integrable
symmetric strain and a volume-singular remainder supported by the true
sectional jumps. The remainder has not yet been identified as an ambient
rectifiable jump measure. -/
theorem basis_strain (ho : IsOpen U) (hi : IntegrableOn w U) (hs : BasisData U w B) :
    ∃ (J : Set (Body d)) (E : Body d → Body d →L[ℝ] Body d),
      MeasurableSet J ∧ J ⊆ U ∧ volume J = 0 ∧ Carries U w B J ∧
      Integrable E volume ∧ (∀ x p q, ⟪E x p,q⟫ = ⟪E x q,p⟫) ∧
      ∀ p q, (bd_of_basis ho hi B hs).entry p q =
        ((bd_of_basis ho hi B hs).entry p q).restrict J +
          volume.withDensityᵥ (fun x => ⟪E x p,q⟫) := by
  let b := bd_of_basis ho hi B hs
  obtain ⟨J,hJ,hU,h0,hc,ht,_⟩ := sectional_carrier ho hi hs
  refine ⟨J,strainFrom b J,hJ,hU,h0,hc,strain_integrable b J,strain_symm b ho J,?_⟩
  intro p q
  rw [← ht.strain_measure ho hJ p q,VectorMeasure.restrict_add_restrict_compl hJ]

#print axioms strain_product
#print axioms Concentrated.strain_measure
#print axioms basis_strain

end NonLocalLib.Application.P19.BoundedDeformation
