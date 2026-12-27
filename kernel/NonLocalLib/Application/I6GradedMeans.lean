module

public import NonLocalLib.Application.I6GradedEmbedding
public import NonLocalLib.Application.I6GradedProjected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean projection and a spectral first-order estimate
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


def Means (W : Submodule ℝ H) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ v : F, ∃ w ∈ W, ‖B.inc v-w‖ ≤ K * ‖v‖

variable {B} {W : Submodule ℝ H} [W.HasOrthogonalProjection] {K R : ℝ}

theorem Means.control (P : B.Means W K) {v : H} (hv : B.sob 1 v R) :
    ‖v-W.starProjection v‖ ≤ K * R := by
  have lim := ((B.load_limit v).sub
    ((W.starProjection.continuous.tendsto _).comp (B.load_limit v))).norm
  apply le_of_tendsto lim (Eventually.of_forall _)
  intro S
  have h : ‖B.series S (B.coeff v)‖ ≤ R := by
    apply le_of_sq_le_sq _ hv.1
    rw [B.norm_series]
    simpa only [Real.rpow_one,coeff] using hv.2 S
  obtain ⟨z,hz,hz'⟩ := P.2 (B.series S (B.coeff v))
  rw [B.image_series] at hz'
  exact (residual_le _ hz).trans (hz'.trans (mul_le_mul_of_nonneg_left h P.1))

theorem sob_energy (B : Base H F) (u : F) : B.sob 1 (B.inc u) ‖u‖ := by
  refine ⟨norm_nonneg _,fun S => ?_⟩
  let d := B.coeff (B.inc u)
  have h : ⟪B.series S d,u⟫ = ‖B.series S d‖^2 := by
    rw [B.norm_series,series,sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [real_inner_smul_left,B.weak]
    unfold d coeff
    ring
  have ht := sq_nonneg ‖B.series S d - u‖
  rw [norm_sub_sq_real,h] at ht
  have hi : ‖B.series S d‖^2 ≤ ‖u‖^2 := by linarith only [ht]
  rw [B.norm_series] at hi
  simpa only [Real.rpow_one,d,coeff] using hi

end Base

end NonLocalLib.Application.I6.Graded
