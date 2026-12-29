module
public import NonLocalLib.Application.P19RadonNikodym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Assemble the scalar Radon–Nikodym coefficients into a single integrable symmetric strain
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

abbrev axes (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ

def strainFrom (h : BD U w) (J : Set (Body d)) (x : Body d) : Body d →L[ℝ] Body d :=
  ∑ i, ∑ j, (bulkCoeff h J (axes d i) (axes d j) x) •
    InnerProductSpace.rankOne ℝ (axes d j) (axes d i)

theorem strain_integrable (h : BD U w) (J : Set (Body d)) :
    Integrable (strainFrom h J) volume := by
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (bulk_integrable h J (axes d i) (axes d j)).smul_const _

theorem strain_eval (h : BD U w) (J : Set (Body d)) (x p q : Body d) :
    ⟪strainFrom h J x p,q⟫ =
      ∑ i, ∑ j, bulkCoeff h J (axes d i) (axes d j) x *
        (⟪axes d i,p⟫ * ⟪axes d j,q⟫) := by
  change ⟪ContinuousLinearMap.apply ℝ (Body d) p (strainFrom h J x),q⟫ = _
  simp only [strainFrom,map_sum,map_smul,ContinuousLinearMap.apply_apply,
    InnerProductSpace.rankOne_apply,sum_inner,real_inner_smul_left]

theorem strain_symm (h : BD U w) (ho : IsOpen U) (J : Set (Body d)) (x p q : Body d) :
    ⟪strainFrom h J x p,q⟫ = ⟪strainFrom h J x q,p⟫ := by
  rw [strain_eval,strain_eval,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [bulk_symm h ho J (axes d i) (axes d j),mul_comm ⟪axes d i,p⟫]

theorem tensor_expansion (T : Body d →ₗ[ℝ] Body d →ₗ[ℝ] ℝ) (p q : Body d) :
    (∑ i, ∑ j, T (axes d i) (axes d j) * (⟪axes d i,p⟫ * ⟪axes d j,q⟫)) = T p q := by
  conv_rhs =>
    rw [← (axes d).sum_repr' p,← (axes d).sum_repr' q]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Concentrated.strain_on (hc : Concentrated h J)
    (ho : IsOpen U) (hj : MeasurableSet J) (p q : Body d) (ha : MeasurableSet A) :
    (∫ x in A, ⟪strainFrom h J x p,q⟫) = h.entry p q (A ∩ Jᶜ) := by
  have hi (i j : Fin d) : Integrable (fun x => bulkCoeff h J (axes d i) (axes d j) x *
      (⟪axes d i,p⟫ * ⟪axes d j,q⟫)) (volume.restrict A) :=
    ((bulk_integrable h J _ _).mul_const _).integrableOn
  simp_rw [strain_eval]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j),integral_mul_const,hc.coeff_on hj _ _ ha]
  exact tensor_expansion (h.tensor ho (ha.inter hj.compl)) p q

#print axioms strain_integrable
#print axioms strain_eval
#print axioms strain_symm
#print axioms tensor_expansion
#print axioms Concentrated.strain_on

end NonLocalLib.Application.P19.BoundedDeformation
