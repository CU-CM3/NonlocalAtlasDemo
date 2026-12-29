module
public import NonLocalLib.Application.P19JumpIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · All tensor entries of the jump restriction from the signed basis projections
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
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}
variable {T : TraceCarrier k U w}

theorem face_tensor_symm (hi : Integrable T.jump (crackMass T)) (A : Set (Body d))
    (p q : Body d) : faceTensor hi A p q = faceTensor hi A q p := by
  change (∫ x in A, faceCoeff T p q x ∂crackMass T) = ∫ x in A, faceCoeff T q p x ∂crackMass T
  exact integral_congr_ae (Eventually.of_forall fun x => jump_form_symm (T.jump x) (T.normal x) p q)

theorem face_tensor_self (hi : Integrable T.jump (crackMass T)) (A : Set (Body d))
    (p : Body d) :
    faceTensor hi A p p = ∫ x in A, ⟪T.jump x,p⟫ * ⟪T.normal x,p⟫ ∂crackMass T :=
  integral_congr_ae (Eventually.of_forall fun x => jump_form_self (T.jump x) (T.normal x) p)

theorem Matches.tensor (hm : Matches T B) (hd : d = k+1)
    (hs : BasisData U w B) (h : BD U w) (ho : IsOpen U) (ha : MeasurableSet A) :
    h.tensor ho (ha.inter T.charts.borel) = faceTensor (hm.finite hd hs) A := by
  apply sub_eq_zero.mp
  apply tensor_zero_unit _ _ B
  · intro i j hn
    obtain ⟨F⟩ := (hs i j hn).fields hn
    rw [LinearMap.sub_apply,LinearMap.sub_apply,sub_eq_zero,face_tensor_self]
    exact (hm i j hn).formula h ho hd (normalized_norm hn) F ha
  intro p q
  simp only [LinearMap.sub_apply]
  rw [h.tensor_symm ho _ p q,face_tensor_symm _ _ p q]

theorem Matches.face_measure (hm : Matches T B) (hd : d = k+1)
    (hs : BasisData U w B) (h : BD U w) (ho : IsOpen U) (e : Body d) :
    (h.entry e e).restrict T.set =
      (crackMass T).withDensityᵥ (fun x => ⟪T.jump x,e⟫ * ⟪T.normal x,e⟫) := by
  apply VectorMeasure.ext
  intro A ha
  rw [VectorMeasure.restrict_apply _ T.charts.borel ha,
    withDensityᵥ_apply (pair_integrable (hm.finite hd hs) _ _) ha,
    ← face_tensor_self (hm.finite hd hs),← hm.tensor hd hs h ho ha]
  rfl

#print axioms face_tensor_symm
#print axioms face_tensor_self
#print axioms Matches.tensor
#print axioms Matches.face_measure

end NonLocalLib.Application.P19.BoundedDeformation
