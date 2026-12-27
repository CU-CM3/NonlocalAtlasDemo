module

public import NonLocalLib.Application.I6GradedCapped
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison with energy-space obstacle projections

Clipping is required only on the ordinary base form domain. The offset is the projection of zero. No fractional regularity of the minimizer is assumed.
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


variable {p q z w z₀ : H} {K : Set H} {μ C : ℝ}

theorem projection_pair (hz : 0 ≤ ⟪μ • z+p,w-z⟫) (hw : 0 ≤ ⟪μ • w+q,z-w⟫) :
    μ * ‖z-w‖ ≤ ‖p-q‖ := by
  by_cases he : z = w
  · subst w
    simp
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have h : ⟪μ • (z-w)+(p-q),z-w⟫ ≤ 0 := by
    rw [show w-z = -(z-w) by abel,inner_neg_right] at hz
    rw [smul_sub,← add_sub_add_comm,inner_sub_left]
    exact sub_nonpos.mpr ((neg_nonneg.mp hz).trans hw)
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
  have hl := (neg_le_abs _).trans (abs_real_inner_le_norm (p-q) (z-w))
  apply le_of_mul_le_mul_right _ hp
  linarith only [h,hl]

def Clips (K : Set H) (μ : ℝ) (z₀ : H) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ g : F, ∃ d : F, ‖d‖^2 ≤ C + C*‖g‖^2 ∧
    z₀ + B.inc d ∈ K ∧ ∀ x ∈ K, 0 ≤ ⟪μ • (z₀ + B.inc d) + B.inc g,x - (z₀ + B.inc d)⟫

def clipFactor (μ C : ℝ) := 2*(C+(μ⁻¹)^2)

theorem clip_positive (hμ : 0 < μ) (hc : 0 ≤ C) : 0 < clipFactor μ C := by
  unfold clipFactor
  positivity

variable {B}

theorem Clips.comparison (P : B.Clips K μ z₀ C) (hμ : 0 < μ)
    (hz : z ∈ K) (h : ∀ x ∈ K, 0 ≤ ⟪μ • z + p,x-z⟫)
    {M : ℝ} (hm : 0 ≤ M) (S : Finset ℕ) (g : F) :
    B.capped S M (z-z₀) ≤ 2*C + clipFactor μ C * (‖g‖^2 + M*‖p-B.inc g‖^2) := by
  obtain ⟨d,hd,ha,hb⟩ := P.2 g
  have hh := (le_inv_mul_iff₀ hμ).mpr (projection_pair (h _ ha) (hb _ hz))
  rw [← sub_sub] at hh
  have he := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [mul_pow] at he
  apply (B.capped_lower hm S (z-z₀) d).trans
  apply (mul_le_mul_of_nonneg_left
    (add_le_add hd (mul_le_mul_of_nonneg_left he hm)) (by norm_num : (0:ℝ) ≤ 2)).trans
  have h₁ := mul_nonneg (sq_nonneg μ⁻¹) (sq_nonneg ‖g‖)
  have h₂ := mul_nonneg P.1 (mul_nonneg hm (sq_nonneg ‖p - B.inc g‖))
  unfold clipFactor
  linarith only [h₁,h₂]

end Base

end NonLocalLib.Application.I6.Graded
