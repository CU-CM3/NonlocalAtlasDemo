module

public import NonLocalLib.Application.G7ConsistencyEvent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Consequences of simultaneous unbiased moment control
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

structure Unbiased (A : Chart P μ h) (z : Fin n → E) (i : Fin n) (K δ : ℝ) : Prop where
  degree : NonLocalLib.Application.G7Tests.degree A z i ≤ K
  first : ∀ k, |A.empirical z i (some (k,none))/h| ≤ K*δ
  second : ∀ k l, |A.empirical z i (some (k,some l)) -
    (if k=l then 2*P.C else 0)| ≤ K*δ*h

theorem weighted_rem (hh : 0 < h)
    (he : ∀ y, A.w (z i) y ≠ 0 → |residual A (z i) v a M y| ≤ W*h^2) :
    |remTerm A z i v a M| ≤ degree A z i * W := by
  have hb (j : Fin n) :
      |A.w (z i) (z j)*residual A (z i) v a M (z j)| ≤ A.w (z i) (z j)*(W*h^2) := by
    by_cases hw : A.w (z i) (z j) = 0
    · simp [hw]
    rw [abs_mul,abs_of_nonneg (A.bound _ _).1]
    exact mul_le_mul_of_nonneg_left (he _ hw) (A.bound _ _).1
  rw [remTerm,abs_div,abs_of_nonneg (show 0 ≤ (n:ℝ)*h^(d+2) by positivity)]
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun j _ => hb j))) (by positivity)).trans_eq ?_
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Fin.pos i)
  rw [← Finset.sum_mul,degree,pow_add]
  field_simp

theorem linear_error (hu : Unbiased A z i K δ) (ha : ∀ k, |a k| ≤ T) :
    |∑ k, a k * (A.empirical z i (some (k,none))/h)| ≤ d*(T*(K*δ)) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have he (k : Fin d) (_ : k ∈ Finset.univ) :
      |a k * (A.empirical z i (some (k,none))/h)| ≤ T*(K*δ) := by
    rw [abs_mul]
    exact mul_le_mul (ha k) (hu.first k) (abs_nonneg _) ((abs_nonneg _).trans (ha k))
  simpa using Finset.sum_le_sum he

end NonLocalLib.Application.G8.Debias
