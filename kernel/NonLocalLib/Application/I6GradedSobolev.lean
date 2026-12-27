module

public import NonLocalLib.Application.I6GradedBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral norm bounds specified by all finite truncations

Bounding every partial sum by R² is equivalent to membership with norm at most R, including at the order one half. No replacement by an unweighted L² bound is used.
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


def sob (t : ℝ) (x : H) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ S : Finset ℕ, (∑ i ∈ S, (B.e i)^t * ⟪B.basis i,x⟫^2) ≤ R^2

def coeff (x : H) (i : ℕ) := ⟪B.basis i,x⟫

theorem load_limit (x : H) : Tendsto (fun S => B.load S (B.coeff x)) atTop (𝓝 x) := by
  have h := B.basis.hasSum_repr x
  simp only [HilbertBasis.repr_apply_apply] at h
  exact h

theorem square_sum (x : H) :
    HasSum (fun i => ⟪B.basis i,x⟫^2) (‖x‖^2) :=
  NonLocalLib.Application.N19.Spectral.parseval B.basis x

theorem at_zero (x : H) : B.sob 0 x ‖x‖ := by
  refine ⟨norm_nonneg _,fun S => ?_⟩
  simp only [Real.rpow_zero,one_mul]
  exact ((B.square_sum x).summable.sum_le_tsum S (fun i _ => sq_nonneg _)).trans_eq (B.square_sum x).tsum_eq

variable {B} {x z : H} {r t R T : ℝ}

theorem sob.mono (h : B.sob t x R) (hrt : R ≤ T) : B.sob t x T :=
  ⟨h.1.trans hrt,fun S => (h.2 S).trans (pow_le_pow_left₀ h.1 hrt 2)⟩

theorem sob.norm (h : B.sob 0 x R) : ‖x‖ ≤ R := by
  have hh : ‖x‖^2 ≤ R^2 := by
    apply le_of_tendsto (B.square_sum x) (Eventually.of_forall _)
    intro S
    simpa only [Real.rpow_zero,one_mul] using h.2 S
  nlinarith [h.1]

theorem sob.sub (hx : B.sob t x R) (hz : B.sob t z T) :
    B.sob t (x-z) (2*(R+T)) := by
  refine ⟨by linarith [hx.1,hz.1],fun S => ?_⟩
  have term (i : ℕ) :
      (B.e i)^t * ⟪B.basis i,x-z⟫^2 ≤
        2 * ((B.e i)^t * ⟪B.basis i,x⟫^2 + (B.e i)^t * ⟪B.basis i,z⟫^2) := by
    rw [inner_sub_right,← mul_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (⟪B.basis i,x⟫+⟪B.basis i,z⟫)])
      (Real.rpow_nonneg (B.e_pos i).le _)
  apply (Finset.sum_le_sum (s:=S) fun i _ => term i).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  nlinarith [hx.2 S,hz.2 S,hx.1,hz.1]

end Base

end NonLocalLib.Application.I6.Graded
