module

public import NonLocalLib.Application.I6GradedTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform estimates independent of discretization and height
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

open NonLocalLib.Kernel.Energy
variable [CompleteSpace H] [CompleteSpace E]
    {U : Submodule ℝ F} [U.HasOrthogonalProjection] {V : Submodule ℝ E}
    [V.HasOrthogonalProjection] {L : ℝ} {D : Slab B E s Y}

namespace Mesh



theorem symmetric (J : E →L[ℝ] H) : (state J).IsSymmetric := by
  intro x y
  change ⟪J (J.adjoint x),y⟫ = ⟪x,J (J.adjoint y)⟫
  rw [← J.adjoint_inner_right,J.adjoint_inner_left]

theorem extension_bound (D : Slab B E s Y) (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (x : H) : ‖extension D.J V x‖ ≤ B.embed s * ‖x‖ := by
  let v := extension D.J V x
  by_cases h0 : v = 0
  · change ‖v‖ ≤ _
    rw [h0,norm_zero]
    exact mul_nonneg (B.embed_pos _).le (norm_nonneg _)
  have hp : ‖v‖^2 = ⟪x,D.J v⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    exact extension_weak D.J x v (extension_mem D.J V x)
  have h : ‖v‖ * ‖v‖ ≤ B.embed s * ‖x‖ * ‖v‖ := by
    rw [← sq,hp]
    apply (real_inner_le_norm _ _).trans
    exact (mul_le_mul_of_nonneg_left ((D.strong v).to_L2 D.order.1.le)
      (norm_nonneg x)).trans_eq (by ring)
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr h0)

theorem discrete_op (D : Slab B E s Y) (V : Submodule ℝ E) [V.HasOrthogonalProjection] :
    ‖discrete D.J V‖ ≤ (B.embed s)^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro x
  apply ((D.strong (extension D.J V x)).to_L2 D.order.1.le).trans
  exact (mul_le_mul_of_nonneg_left (extension_bound D V x) (B.embed_pos s).le).trans_eq
    (by ring)

def dataFactor (B : Base H F) (s : ℝ) := 2 * (B.embed (2*s) + 1)

omit [CompleteSpace H] in
theorem data_pos (B : Base H F) (s : ℝ) : 1 ≤ dataFactor B s := by
  unfold dataFactor
  linarith [B.embed_pos (2*s)]

theorem adjoint_data (D : Slab B E s Y) {R T : ℝ} {z u : H}
    (hz : B.sob (1-s) z R) (hu : B.sob (1-s) u T) :
    B.sob (1-s) (state D.J z - u) (dataFactor B s * (R+T)) := by
  apply ((D.stability hz).sub hu).mono
  unfold dataFactor
  nlinarith [hz.1,hu.1,B.embed_pos (2*s)]

end Mesh

end NonLocalLib.Application.I6.Graded
