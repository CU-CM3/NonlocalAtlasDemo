module

public import NonLocalLib.Application.I6GradedSobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral embeddings with constants fixed by the first eigenvalue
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


def embed (t : ℝ) := Real.sqrt ((B.c^2)^(-t))

theorem embed_pos (t : ℝ) : 0 < B.embed t :=
  Real.sqrt_pos.2 (Real.rpow_pos_of_pos (sq_pos_of_pos B.pos) _)

theorem embed_sq (t : ℝ) : B.embed t ^ 2 = (B.c^2)^(-t) :=
  Real.sq_sqrt (Real.rpow_nonneg (sq_nonneg _) _)

variable {B} {x z : H} {t r R T : ℝ}

theorem sob.transfer (h : B.sob t x R) (K : ℝ) (hk : 0 ≤ K)
    (bd : ∀ i, (B.e i)^r * ⟪B.basis i,z⟫^2 ≤ K^2 * ((B.e i)^t * ⟪B.basis i,x⟫^2)) :
    B.sob r z (K*R) := by
  refine ⟨mul_nonneg hk h.1,fun S => ?_⟩
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.2 S) (sq_nonneg K))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => bd i

theorem sob.embed_le (h : B.sob t x R) (hrt : r ≤ t) :
    B.sob r x (B.embed (t-r) * R) := by
  apply h.transfer _ (B.embed_pos _).le
  intro i
  rw [← mul_assoc,B.embed_sq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have pow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos B.pos) (B.low i)
    (neg_nonpos.mpr (sub_nonneg.mpr hrt))
  apply le_trans _ (mul_le_mul_of_nonneg_right pow (Real.rpow_nonneg (B.e_pos i).le t))
  rw [← Real.rpow_add (B.e_pos i),show -(t-r)+t = r by ring]

theorem sob.to_L2 (h : B.sob t x R) (ht : 0 ≤ t) :
    ‖x‖ ≤ B.embed t * R := by
  simpa only [sub_zero] using (h.embed_le ht).norm

theorem sob.of_L2 (h : ∀ S : Finset ℕ, (∑ i ∈ S, ⟪B.basis i,x⟫^2) ≤ R^2)
    (hr : 0 ≤ R) : B.sob 0 x R := by
  refine ⟨hr, fun S => ?_⟩
  simpa only [Real.rpow_zero,one_mul] using h S

end Base

end NonLocalLib.Application.I6.Graded
