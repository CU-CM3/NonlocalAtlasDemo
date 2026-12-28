module

public import NonLocalLib.Application.H7FifthRealization
public import NonLocalLib.Application.H9ContinueVolterraSolution
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The bounded sectorial transfer family on a narrow sector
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


theorem from_sector : sectorPoints θ ⊆ fullRegion θ := by
  rintro _ ⟨r,φ,hr,hp,h⟩
  exact ⟨r,φ,hr,hp,h.symm⟩

theorem narrow_slit (A : Narrow K d θ) : sectorPoints θ ⊆ Complex.slitPlane :=
  from_sector.trans (sector_slit A)

variable (A : Narrow K d θ) (ha : 0 < α) (ha' : α < 1)
  (S : Sectorial T K) (hK : 0 < K)

def transferPencil (α : ℝ) (S : Sectorial T K) (hK : 0 < K) (z : ℂ) : E →L[ℂ] E :=
  1 + (z ^ (α:ℂ)) • continuousOperator S hK

def transfer (α : ℝ) (S : Sectorial T K) (hK : 0 < K) (z : ℂ) : E →L[ℂ] E :=
  z⁻¹ • (continuousOperator S hK * Ring.inverse (transferPencil α S hK z))

include A ha ha' in
theorem transfer_unit (hz : z ∈ sectorPoints θ) : IsUnit (transferPencil α S hK z) :=
  ContinuousLinearMap.isUnit_iff_bijective.mpr
    (pencil_bijective S hK (shift_range A ha.le ha'.le (from_sector hz)))

include A ha ha' in
theorem transfer_apply (hz : z ∈ sectorPoints θ) (v : E) :
    transfer α S hK z v = exactTime true α T (resolve T v) z := by
  let y := resolve T v (z^(α:ℂ))
  have h : transferPencil α S hK z y = v :=
    resolves S hK v _ (shift_range A ha.le ha'.le (from_sector hz))
  have hi : Ring.inverse (transferPencil α S hK z) v = y := by
    rw [← h]
    change (Ring.inverse (transferPencil α S hK z) * transferPencil α S hK z) y = y
    rw [Ring.inverse_mul_cancel _ (transfer_unit A ha ha' S hK hz)]
    rfl
  change z⁻¹ • T (Ring.inverse (transferPencil α S hK z) v) = z⁻¹ • T y
  rw [hi]

include A ha ha' in
theorem transfer_decay : Decay (transfer α S hK) θ (1+α) (gain K) := by
  have hg := zero_lt_one.trans_le (gain_one hK.le)
  refine ⟨A.angle,A.limit,by linarith,hg,?_,?_⟩
  · have hh : DifferentiableOn ℂ (transferPencil α S hK) (sectorPoints θ) :=
      (differentiableOn_const 1).fun_add
        (((power_diff α).mono (narrow_slit A)).smul_const (continuousOperator S hK))
    have di : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) (sectorPoints θ) :=
      differentiableOn_id.inv (fun _ h => Complex.slitPlane_ne_zero (narrow_slit A h))
    exact di.smul ((differentiableOn_const _).mul
      (hh.inverse (fun _ h => transfer_unit A ha ha' S hK h)))
  intro z hz
  have hn := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (narrow_slit A hz))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  have hp := shift_range A ha.le ha'.le (from_sector hz)
  have hx := (resolves S hK v _ hp).shift S hp hK.le
  rw [norm_shift] at hx
  rw [transfer_apply A ha ha' S hK hz,exactTime,norm_smul,norm_inv]
  have h : ‖z‖^α * ‖T (resolve T v (NonLocalLib.Application.H7.OneSided.shift α z))‖
      ≤ ‖z‖^(0:ℝ) * (gain K * ‖v‖) := by rwa [Real.rpow_zero,one_mul]
  refine (scaled hn h).trans_eq ?_
  rw [show 0-α-1 = -(1+α) by ring]
  ring

#print axioms transfer_decay

end NonLocalLib.Application.H7.Fifth
