module

public import NonLocalLib.Application.I6GradedResponse
public import NonLocalLib.Application.I6GradedEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sharp energy-to-fractional-trace inequality on the truncated cylinder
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


theorem strong (z : E) : B.sob s (D.J z) ‖z‖ := by
  refine ⟨norm_nonneg _,fun S => ?_⟩
  let d (i : ℕ) := (B.e i)^s * ⟪B.basis i,D.J z⟫
  let x := D.J.adjoint (B.load S d)
  let R := ∑ i ∈ S, (B.e i)^s * ⟪B.basis i,D.J z⟫^2
  have norm : ‖x‖^2 ≤ R := by
    unfold x R
    rw [D.load_norm]
    apply Finset.sum_le_sum
    intro i hi
    apply (mul_le_mul_of_nonneg_left (bottom_upper D.order (B.e_pos i) D.height)
      (sq_nonneg (d i))).trans_eq
    have hp := Real.rpow_pos_of_pos (B.e_pos i) s
    unfold d
    field_simp
  have pair : ⟪x,z⟫ = R := by
    unfold x R
    rw [D.J.adjoint_inner_left,real_inner_comm,B.load_inner]
    apply Finset.sum_congr rfl
    intro i hi
    unfold d
    ring
  have hn := sq_nonneg ‖x-z‖
  rw [norm_sub_sq_real,pair] at hn
  change R ≤ _
  linarith only [norm,hn]

theorem op_norm : ‖D.J‖ ≤ B.embed s := by
  exact D.J.opNorm_le_bound (B.embed_pos s).le fun z =>
    (D.strong z).to_L2 D.order.1.le

theorem gain {x : H} {t R : ℝ} (h : B.sob t x R) :
    B.sob (t+2*s) (D.J (D.J.adjoint x)) R := by
  rw [← one_mul R]
  apply h.transfer 1 zero_le_one
  intro i
  have hp := B.e_pos i
  have h₁ := value_nonneg D.order hp (left_mem_Icc.mpr D.height.le)
  have h₂ := pow_le_pow_left₀ h₁ (bottom_upper D.order hp D.height) 2
  rw [D.coefficient,mul_pow,← mul_assoc,one_pow,one_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hp.le _)).trans_eq
  rw [Real.rpow_add hp,show 2*s=s+s by ring,Real.rpow_add hp,div_pow]
  field_simp

theorem stability {x : H} {t R : ℝ} (h : B.sob t x R) :
    B.sob t (D.J (D.J.adjoint x)) (B.embed (2*s) * R) := by
  have hs : t ≤ t+2*s := by linarith [D.order.1]
  simpa only [add_sub_cancel_left] using (D.gain h).embed_le hs

#print axioms strong

end Slab

end NonLocalLib.Application.I6.Graded
