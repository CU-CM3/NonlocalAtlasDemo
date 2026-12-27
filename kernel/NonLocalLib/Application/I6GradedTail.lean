module

public import NonLocalLib.Application.I6GradedStrong
public import NonLocalLib.Application.I6GradedCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncation error in the original spectral L² space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {B : Base H F}

namespace Slab
variable (D : Slab B E s Y)

variable [CompleteSpace H] [CompleteSpace E]


def tailFactor (s c : ℝ) := 2/(c^2)^s

theorem tail {x u : H} (hu : fractional B.basis B.e s x u) :
    ‖u - D.J (D.J.adjoint x)‖ ≤ tailFactor s B.c * Real.exp (-(B.c*Y/2)) * ‖x‖ := by
  apply Base.sob.norm (B:=B)
  have hp := B.pos
  apply (B.at_zero x).transfer _ (by unfold tailFactor; positivity)
  intro i
  have hm := B.e_pos i
  have h : ⟪B.basis i,u⟫ = ⟪B.basis i,x⟫ / (B.e i)^s := by
    rw [eq_div_iff (Real.rpow_pos_of_pos hm s).ne',mul_comm]
    exact congrFun hu.2 i
  rw [Real.rpow_zero,one_mul,one_mul,inner_sub_right,h,D.coefficient,
    show ⟪B.basis i,x⟫ / (B.e i)^s - value s (B.e i) Y 0 * ⟪B.basis i,x⟫ =
      (1/(B.e i)^s - value s (B.e i) Y 0)*⟪B.basis i,x⟫ by ring,mul_pow]
  have h' := pow_le_pow_left₀ (abs_nonneg _)
    (exponential_trace D.order B.pos (B.low i) D.height.le) 2
  rw [sq_abs] at h'
  exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)

theorem tailFactor_pos {c : ℝ} (hs : 0 < c) (s : ℝ) : 0 < tailFactor s c :=
  div_pos (by norm_num) (Real.rpow_pos_of_pos (sq_pos_of_pos hs) _)

theorem tail_count {N : ℝ} {n : ℕ} (hN : 0 < N) (hy : 1 ≤ Y)
    (height : (1+s)/((n:ℝ)+1) * Real.log N ≤ B.c * Y / 2)
    {R : ℝ} {x u : H} (hx : B.sob (1-s) x R) (hu : fractional B.basis B.e s x u) :
    ‖u - D.J (D.J.adjoint x)‖ ≤
      (tailFactor s B.c * B.embed (1-s)) * Mesh.countRate Y (2*s) (1+s) N n * R := by
  have hc := B.pos
  have ht := tailFactor_pos hc s
  have h : Real.exp (-(B.c*Y/2)) ≤ N^(-((1+s)/((n:ℝ)+1))) := by
    rw [Real.rpow_def_of_pos hN,Real.exp_le_exp,mul_neg,mul_comm (Real.log N)]
    exact neg_le_neg height
  have h' := h.trans (le_mul_of_one_le_left (Real.rpow_nonneg hN.le _)
    (Real.one_le_rpow hy (by linarith [D.order.1] : 0 ≤ 2*s)))
  apply (D.tail hu).trans
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h' ht.le)
    (hx.to_L2 (sub_nonneg.mpr D.order.2.le)) (norm_nonneg _)
    (mul_nonneg ht.le ((Real.exp_pos _).le.trans h'))).trans_eq (by unfold Mesh.countRate; ring)

#print axioms tail_count

end Slab

end NonLocalLib.Application.I6.Graded
