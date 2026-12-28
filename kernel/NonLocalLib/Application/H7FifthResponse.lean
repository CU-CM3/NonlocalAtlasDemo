module

public import NonLocalLib.Application.H7FifthTransfer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Resolvent identities on both sides of a nonsymmetric weak inverse
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
variable [CompleteSpace E] {p q a : ℝ} {x y : ℝ → E} {smooth : Bool}
variable (A : Narrow K d θ) (ha : 0 < α) (ha' : α < 1)
  (S : Sectorial T K) (hK : 0 < K)


include A ha ha' in
theorem transfer_commute (hz : z ∈ sectorPoints θ) (v : E) :
    transfer α S hK z (T v) = T (transfer α S hK z v) := by
  let y := resolve T v (z^(α:ℂ))
  have h : y + z^(α:ℂ) • T y = v :=
    resolves S hK v _ (shift_range A ha.le ha'.le (from_sector hz))
  have hi : Ring.inverse (transferPencil α S hK z) (T v) = T y := by
    have hv : transferPencil α S hK z (T y) = T v := by
      change T y + z^(α:ℂ) • T (T y) = T v
      rw [← map_smul,← map_add,h]
    rw [← hv]
    change (Ring.inverse (transferPencil α S hK z) * transferPencil α S hK z) (T y) = T y
    rw [Ring.inverse_mul_cancel _ (transfer_unit A ha ha' S hK hz)]
    rfl
  rw [transfer_apply A ha ha' S hK hz v]
  change z⁻¹ • T (Ring.inverse (transferPencil α S hK z) (T v)) = T (z⁻¹ • T y)
  rw [hi,map_smul]

include A ha ha' in
theorem transfer_left (hz : z ∈ sectorPoints θ) (v : E) :
    transfer α S hK z (T v) + scalarMode α z • transfer α S hK z v =
      scalarMode (1+α) z • T v := by
  have hn := Complex.slitPlane_ne_zero (narrow_slit A hz)
  have he : scalarMode α z * z^(α:ℂ) = 1 := by
    rw [scalarMode,Complex.ofReal_neg,← Complex.cpow_add _ _ hn,neg_add_cancel,Complex.cpow_zero]
  have he' : scalarMode α z * z⁻¹ = scalarMode (1+α) z := by
    simpa only [pow_one,Nat.cast_one] using scalar_power hn 1 α
  have hh : transfer α S hK z (v + z^(α:ℂ) • T v) = z⁻¹ • T v := by
    change z⁻¹ • T ((Ring.inverse (transferPencil α S hK z) * transferPencil α S hK z) v) = _
    rw [Ring.inverse_mul_cancel _ (transfer_unit A ha ha' S hK hz)]
    rfl
  have hi := congrArg (fun x => scalarMode α z • x) hh
  rw [map_add,map_smul,smul_add,smul_smul,he,one_smul,smul_smul,he',add_comm] at hi
  exact hi

def slab (α : ℝ) (S : Sectorial T K) (hK : 0 < K) (t : ℝ) : E →L[ℂ] E :=
  bromwich 1 t (transfer α S hK)

include A ha ha' in
theorem slab_cont : Continuous (slab α S hK) :=
  (transfer_decay A ha ha' S hK).bromwich_cont zero_lt_one

#print axioms transfer_left
#print axioms transfer_commute

end NonLocalLib.Application.H7.Fifth
