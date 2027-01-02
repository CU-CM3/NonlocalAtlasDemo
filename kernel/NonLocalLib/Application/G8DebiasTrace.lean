module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasGood
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Covariance, trace and the discrepancy of a fitted test
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

open NonLocalLib.Application.G7Tests

variable {d n : ℕ} {E : Type} [MeasurableSpace E] {μ : Measure E} {P : Profile d} {h δ K : ℝ}
    {A : Chart P μ h} {z : Fin n → E} {i : Fin n} {v : E → ℝ}
    {a : Fin d → ℝ} {M : Fin d → Fin d → ℝ} {T J W : ℝ}

theorem quadratic_error (hu : Unbiased A z i K δ) (hm : ∀ k l, |M k l| ≤ J) :
    |(∑ k, ∑ l, M k l * A.empirical z i (some (k,some l))) - 2*P.C*(∑ k, M k k)| ≤
      d*(d*(J*(K*δ*h))) := by
  let q k l := M k l * (A.empirical z i (some (k,some l)) - (if k=l then 2*P.C else 0))
  have he : (∑ k, ∑ l, M k l * A.empirical z i (some (k,some l))) -
      2*P.C*(∑ k, M k k) = ∑ k, ∑ l, q k l := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp [q,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_comm]
  have ha (k l : Fin d) (_ : l ∈ Finset.univ) : |q k l| ≤ J*(K*δ*h) := by
    unfold q
    rw [abs_mul]
    exact mul_le_mul (hm k l) (hu.second k l) (abs_nonneg _) ((abs_nonneg _).trans (hm k l))
  have hb (k : Fin d) (_ : k ∈ Finset.univ) : |∑ l, q k l| ≤ d*(J*(K*δ*h)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (ha k)
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum hb

def discrepancy (d : ℕ) (K h δ T J W : ℝ) :=
  d*(T*(K*δ)) + (d*(d*(J*(K*δ*h))))/2 + K*W

theorem fitted (hu : Unbiased A z i K δ) (hh : 0 < h)
    (ha : ∀ k, |a k| ≤ T) (hm : ∀ k l, |M k l| ≤ J) (hw : 0 ≤ W)
    (he : ∀ y, A.w (z i) y ≠ 0 → |residual A (z i) v a M y| ≤ W*h^2) :
    |laplacian A z i v - P.C*(∑ k, M k k)| ≤ discrepancy d K h δ T J W := by
  rw [expand hh A z i v a M,discrepancy]
  have hl := abs_le.mp (linear_error hu ha)
  have hq := abs_le.mp (quadratic_error hu hm)
  have hr := abs_le.mp ((weighted_rem hh he).trans (mul_le_mul_of_nonneg_right hu.degree hw))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end NonLocalLib.Application.G8.Debias
