module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# A normalized update on unit balls

A strict step inequality is needed at the endpoint of the admissible
step-size interval. It is obtained from the exact square identity and
a separate argument when the updated point lies on the boundary.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.DualBall
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p g : E} {τ : ℝ}

def step (τ : ℝ) (p g : E) : E := (1 + τ * ‖g‖)⁻¹ • (p + τ • g)

theorem inner_le (p g : E) : ⟪p, g⟫ ≤ ‖p‖ * ‖g‖ :=
  (Real.le_norm_self _).trans (norm_inner_le_norm _ _)

theorem inside (ht : 0 < τ) (hp : ‖p‖ ≤ 1) (g : E) : ‖step τ p g‖ ≤ 1 := by
  rw [step, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h : 0 < 1 + τ * ‖g‖ := by positivity
  apply le_trans _ (inv_mul_cancel₀ h.ne').le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  exact add_le_add_left hp _

theorem step_eq (ht : 0 < τ) (p g : E) :
    step τ p g - p = τ • g - (τ * ‖g‖) • step τ p g := by
  have h : 0 < 1 + τ * ‖g‖ := by positivity
  have hmul : (1 + τ * ‖g‖) • step τ p g = p + τ • g :=
    smul_inv_smul₀ h.ne' _
  rw [add_smul, one_smul] at hmul
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hmul, add_comm p])

theorem strict (ht : 0 < τ) (hp : ‖p‖ ≤ 1) (hne : step τ p g ≠ p) :
    ‖step τ p g - p‖^2 < 2 * τ * ⟪step τ p g - p, g⟫ := by
  let y := step τ p g
  let d := y - p
  have hg : 0 < ‖g‖ := norm_pos_iff.mpr (by
    intro h
    apply hne
    simp [h, step])
  have diff : d = τ • g - (τ * ‖g‖) • y := step_eq ht p g
  have hy : ‖y‖ < 1 := by
    apply lt_of_le_of_ne (inside ht hp g)
    intro he
    change ‖y‖ = 1 at he
    have hi : ⟪y, d⟫ ≤ 0 := by
      rw [diff, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he]
      have h := inner_le y g
      rw [he, one_mul] at h
      linarith only [mul_le_mul_of_nonneg_left h ht.le]
    have hsmall : ‖y - d‖ ≤ 1 := by simpa [d] using hp
    have hs := pow_le_pow_left₀ (norm_nonneg _) hsmall 2
    rw [norm_sub_sq_real, he] at hs
    have hd : 0 < ‖d‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _
    linarith only [hi, hs, hd]
  have he : d - τ • g = -((τ * ‖g‖) • y) := by rw [diff]; abel
  have hsq := congrArg (fun z : E => ‖z‖^2) he
  rw [norm_sub_sq_real, real_inner_smul_right, norm_neg, norm_smul, norm_smul,
    Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (by positivity)] at hsq
  have hs : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
  change ‖d‖^2 < 2 * τ * ⟪d, g⟫
  linarith only [hsq, mul_lt_mul_of_pos_left hs (show 0 < (τ * ‖g‖)^2 by positivity)]

theorem weak (ht : 0 < τ) (hp : ‖p‖ ≤ 1) (g : E) :
    ‖step τ p g - p‖^2 ≤ 2 * τ * ⟪step τ p g - p, g⟫ := by
  by_cases h : step τ p g = p
  · simp [h]
  · exact (strict ht hp h).le

theorem contact (ht : 0 < τ) (h : step τ p g = p) : ⟪p,g⟫ = ‖g‖ := by
  have he := step_eq ht p g
  rw [h, sub_self, eq_comm, sub_eq_zero, mul_smul] at he
  have eq := smul_right_injective E ht.ne' he
  by_cases hz : g = 0
  · simp [hz]
  have hn := congrArg norm eq
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)] at hn
  have hp : ‖p‖ = 1 := mul_left_cancel₀ (norm_ne_zero_iff.mpr hz) (by rw [← hn, mul_one])
  conv_lhs => rw [eq, real_inner_smul_right, real_inner_self_eq_norm_sq, hp, one_pow, mul_one]

end NonLocalLib.Kernel.DualBall
