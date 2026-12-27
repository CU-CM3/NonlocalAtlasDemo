module

public import NonLocalLib.Application.I6GradedTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Completion of the separated energy space on the truncated cylinder

The energy norm is normalized by dₛ. The dense subspace consists of finite separated modes, polygonal in the vertical variable and zero at the top. The two defining identities specify only the trace and norm of such tensors. No error bound, diagonal response or uniform trace norm is postulated.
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


structure Slab (B : Base H F) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s Y : ℝ) where
  order : s ∈ Ioo (0:ℝ) 1
  height : 0 < Y
  J : E →L[ℝ] H
  lift : ℝ → ℕ → (ℕ → F) →ₗ[ℝ] E
  bottom : ∀ {γ : ℝ} {M : ℕ}, 0 < γ → 0 < M → ∀ w, w M = 0 → J (lift γ M w) = B.inc (w 0)
  norm : ∀ {γ : ℝ} {M : ℕ}, 0 < γ → 0 < M → ∀ w, w M = 0 →
    ‖lift γ M w‖^2 = B.tensor s Y γ M w / constant s
  total : Dense {z | ∃ (γ : ℝ) (M : ℕ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ),
    0 < γ ∧ 0 < M ∧ (∀ i ∈ S, w i M = 0) ∧ z = lift γ M (B.assembly S w)}

namespace Slab
variable (D : Slab B E s Y)

theorem upper (i : ℕ) (z : E) :
    2 * ⟪B.basis i,D.J z⟫ - ‖z‖^2 ≤ value s (B.e i) Y 0 := by
  let P := {x : E | 2 * ⟪B.basis i,D.J x⟫ - ‖x‖^2 ≤ value s (B.e i) Y 0}
  have hc : IsClosed P := isClosed_le
    ((continuous_const.mul (continuous_const.inner D.J.continuous)).sub
      (continuous_norm.pow 2)) continuous_const
  apply closure_minimal _ hc (D.total z)
  rintro x ⟨γ,M,S,w,hg,hM,hw,rfl⟩
  change 2 * ⟪B.basis i,D.J _⟫ - ‖_‖^2 ≤ _
  rw [D.norm hg hM _ (B.assembly_top hw),D.bottom hg hM _ (B.assembly_top hw)]
  apply (B.pairing_upper D.order D.height hg hM (B.basis i) hw).trans
  have h : 0 ≤ value s (B.e i) Y 0 :=
    value_nonneg D.order (B.e_pos i) (left_mem_Icc.mpr D.height.le)
  simp only [orthonormal_iff_ite.mp B.basis.orthonormal,ite_pow,one_pow,
    zero_pow (by decide : 2 ≠ 0),ite_mul,one_mul,zero_mul,Finset.sum_ite_eq']
  split
  · exact le_rfl
  exact h

theorem norm_single [CompleteSpace H] [CompleteSpace E] (i : ℕ) :
    ‖D.J.adjoint (B.basis i)‖^2 ≤ value s (B.e i) Y 0 := by
  have h := D.upper i (D.J.adjoint (B.basis i))
  rw [← D.J.adjoint_inner_left,real_inner_self_eq_norm_sq] at h
  linarith only [h]

end Slab

end NonLocalLib.Application.I6.Graded
