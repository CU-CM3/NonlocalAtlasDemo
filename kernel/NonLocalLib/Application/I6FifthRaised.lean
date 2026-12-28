module

public import NonLocalLib.Application.I6FifthShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing a positive spectral shift from a dense range
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form
variable (D : Form T B A)

variable [CompleteSpace F]

def raised (m : ℝ) := D.loads.map
  (LinearMap.id + m • B.inc.toLinearMap.comp B.inc.adjoint.toLinearMap)

theorem raised_mem {m : ℝ} (y : Lp ℝ 2 (baseVol T)) (v : F) (hv : v ∈ D.strong)
    (he : B.inc.adjoint y = v) : y + m • B.inc v ∈ D.raised m := by
  refine ⟨y,show B.inc.adjoint y ∈ D.strong from he.symm ▸ hv,?_⟩
  change y + m • B.inc (B.inc.adjoint y) = _
  rw [he]

theorem remove_shift {m : ℝ} (hm : 0 < m)
    (dense : Dense (D.raised m : Set (Lp ℝ 2 (baseVol T)))) :
    Dense (D.loads : Set (Lp ℝ 2 (baseVol T))) := by
  let b := (m*‖B.inc‖)^2
  have hb : 0 ≤ b := sq_nonneg _
  apply dense_transfer D.loads (D.raised m) hm hb dense
  rintro _ ⟨x,hx,rfl⟩
  let v := B.inc.adjoint x
  refine ⟨x,hx,?_⟩
  change (m+b)*‖x + m • B.inc v - x‖^2 ≤ b * ‖x + m • B.inc v‖^2
  rw [add_sub_cancel_left,norm_add_sq_real,real_inner_smul_right,← B.inc.adjoint_inner_left]
  change _ ≤ b * (‖x‖^2 + 2 * (m * ⟪v,v⟫) + _)
  rw [real_inner_self_eq_norm_sq]
  have h₁ : ‖m • B.inc v‖^2 ≤ b * ‖v‖^2 := by
    rw [norm_smul,Real.norm_of_nonneg hm.le]
    unfold b
    rw [← mul_pow,mul_assoc]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (B.inc.le_opNorm v) hm.le) 2
  linarith only [mul_le_mul_of_nonneg_left h₁ hm.le,
    mul_nonneg hb (sq_nonneg ‖x‖),mul_nonneg hb (mul_nonneg hm.le (sq_nonneg ‖v‖))]

#print axioms remove_shift

end Form

end NonLocalLib.Application.I6.Graded.Fifth
