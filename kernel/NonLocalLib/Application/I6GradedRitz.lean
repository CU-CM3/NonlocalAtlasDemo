module

public import NonLocalLib.Application.I6GradedBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horizontal elliptic approximation and its dual estimate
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

namespace Base
variable (B : Base H F)

variable {U : Submodule ℝ F} [U.HasOrthogonalProjection]


def residual (U : Submodule ℝ F) [U.HasOrthogonalProjection] :=
  ContinuousLinearMap.id ℝ F - U.starProjection

theorem residual_le (u : F) {z : F} (hz : z ∈ U) : ‖residual U u‖ ≤ ‖u-z‖ := by
  change ‖u - U.starProjection u‖ ≤ _
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0,by rintro _ ⟨x,rfl⟩; exact norm_nonneg _⟩ (⟨z,hz⟩ : U)

theorem residual_contract (U : Submodule ℝ F) [U.HasOrthogonalProjection] (u : F) :
    ‖residual U u‖ ≤ ‖u‖ := by
  simpa using residual_le u (U.zero_mem)

variable [CompleteSpace H] [CompleteSpace F]

def Ritz (U : Submodule ℝ F) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ g : H, ∃ u ∈ U, ‖B.inc.adjoint g - u‖ ≤ K * ‖g‖

variable {B} {K : ℝ}

theorem Ritz.strong (R : B.Ritz U K) (g : H) :
    ‖residual U (B.inc.adjoint g)‖ ≤ K * ‖g‖ := by
  obtain ⟨z,hz,h⟩ := R.2 g
  exact (residual_le _ hz).trans h

theorem Ritz.weak (R : B.Ritz U K) (v : F) :
    ‖B.inc (residual U v)‖ ≤ K * ‖v‖ := by
  let g := B.inc (residual U v)
  by_cases h0 : g = 0
  · change ‖g‖ ≤ _
    rw [h0,norm_zero]
    exact mul_nonneg R.1 (norm_nonneg _)
  have eq : ‖g‖^2 = ⟪residual U v,residual U (B.inc.adjoint g)⟫ := by
    change ‖g‖^2 = ⟪v - U.starProjection v,B.inc.adjoint g - U.starProjection (B.inc.adjoint g)⟫
    rw [inner_sub_right,Submodule.starProjection_inner_eq_zero _ _ (U.starProjection_apply_mem _),
      sub_zero,B.inc.adjoint_inner_right]
    exact (real_inner_self_eq_norm_sq _).symm
  have h : ‖g‖^2 ≤ K * ‖v‖ * ‖g‖ := by
    rw [eq]
    apply (real_inner_le_norm _ _).trans
    exact (mul_le_mul (residual_contract U v) (R.strong g) (norm_nonneg _) (norm_nonneg _)).trans_eq
      (by ring)
  rw [sq] at h
  exact (le_of_mul_le_mul_right h (norm_pos_iff.mpr h0))

theorem Ritz.spectral (R : B.Ritz U K) (S : Finset ℕ) (d : ℕ → ℝ) :
    ‖residual U (B.series S d)‖^2 ≤ K^2 * ∑ i ∈ S, (B.e i * d i)^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (R.strong (B.load S (fun i => B.e i * d i))) 2
  rwa [B.series_solve,mul_pow,B.norm_load] at h

end Base

end NonLocalLib.Application.I6.Graded
