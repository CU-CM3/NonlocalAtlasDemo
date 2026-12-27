module

public import NonLocalLib.Application.I6GradedRegularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The norm of an admissible spectral expansion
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


def size (t : ℝ) (x : H) := Real.sqrt (∑' i, (B.e i)^t * ⟪B.basis i,x⟫^2)

variable {B} {t R : ℝ} {x : H}

theorem sob.exact_norm (h : B.sob t x R) :
    B.sob t x (B.size t x) ∧ B.size t x ≤ R := by
  let a (i : ℕ) := (B.e i)^t * ⟪B.basis i,x⟫^2
  have hn : 0 ≤ a := fun i => mul_nonneg (Real.rpow_nonneg (B.e_pos i).le _) (sq_nonneg _)
  have hs := summable_of_sum_le hn h.2
  have ht : 0 ≤ ∑' i, a i := tsum_nonneg fun i => hn i
  change B.sob t x (Real.sqrt (∑' i, a i)) ∧ Real.sqrt (∑' i, a i) ≤ R
  refine ⟨⟨Real.sqrt_nonneg _,fun S => ?_⟩,Real.sqrt_le_iff.mpr ⟨h.1,?_⟩⟩
  · rw [Real.sq_sqrt ht]
    exact hs.sum_le_tsum S (fun i _ => hn i)
  exact le_of_tendsto hs.hasSum (Eventually.of_forall h.2)

theorem sob.of_zero {x : H} (hx : x = 0) (t : ℝ) : B.sob t x 0 := by
  subst x
  exact ⟨le_rfl,fun S => by simp⟩

end Base

end NonLocalLib.Application.I6.Graded
