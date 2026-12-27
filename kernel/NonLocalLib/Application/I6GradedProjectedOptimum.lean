module

public import NonLocalLib.Application.I6GradedOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Use admissibility of cell averages before estimating the control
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


variable {W : Submodule ℝ H} [W.HasOrthogonalProjection] {μ r : ℝ} {p z : H}

theorem projected_control
    (first : 0 ≤ ⟪μ • z + p, W.starProjection z - z⟫) :
    μ * ‖z - W.starProjection z‖ ≤ ‖p - W.starProjection p‖ := by
  let e := z - W.starProjection z
  have h₀ (x : H) : ⟪W.starProjection x,e⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero _ _ (W.starProjection_apply_mem x)
  have h₁ : ⟪z,e⟫ = ‖e‖^2 := by
    have h : ⟪z-W.starProjection z,e⟫ = ‖e‖^2 := real_inner_self_eq_norm_sq e
    rwa [inner_sub_left,h₀,sub_zero] at h
  have h₂ : 0 ≤ ⟪μ • z + p,-e⟫ := by
    unfold e
    rw [neg_sub]
    exact first
  rw [inner_neg_right,inner_add_left,real_inner_smul_left,h₁] at h₂
  have h₃ := (neg_le_abs _).trans (abs_real_inner_le_norm (p-W.starProjection p) e)
  rw [inner_sub_left,h₀,sub_zero] at h₃
  by_cases he : e = 0
  · change μ * ‖e‖ ≤ _
    simp [he]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr he)
  change μ * ‖e‖ * ‖e‖ ≤ _
  linarith only [h₂,h₃]

theorem projected_pair (hμ : 0 < μ)
    (first : 0 ≤ ⟪μ • z + p, W.starProjection z - z⟫)
    (approx : ‖p-W.starProjection p‖ ≤ r) :
    (∃ q ∈ W, ‖z-q‖ ≤ μ⁻¹*r) ∧
    (∃ q ∈ W, ‖p+μ • z-q‖ ≤ 2*r) := by
  have h := (projected_control first).trans approx
  refine ⟨⟨_,W.starProjection_apply_mem z,(le_inv_mul_iff₀ hμ).2 h⟩,
    ⟨_,W.add_mem (W.starProjection_apply_mem p) (W.smul_mem μ (W.starProjection_apply_mem z)),?_⟩⟩
  rw [add_sub_add_comm,← smul_sub,two_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hμ]
  exact add_le_add approx h

end NonLocalLib.Application.I6.Graded
