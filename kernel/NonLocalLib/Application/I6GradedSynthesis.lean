module

public import NonLocalLib.Application.I6GradedSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identification of order-one expansions with the form domain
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


variable {B} [CompleteSpace F] {x : H} {R : ℝ}

theorem sob.realize (hr : B.sob 1 x R) : ∃ v : F, B.inc v = x := by
  have h₁ (S : Finset ℕ) : (∑ i ∈ S, B.e i * (B.coeff x i)^2) ≤ R^2 := by
    simpa only [Real.rpow_one,coeff] using hr.2 S
  have hs := summable_of_sum_le (fun i => mul_nonneg (B.e_pos i).le (sq_nonneg _)) h₁
  have h : Summable (fun i => B.coeff x i • B.mode i) := by
    apply summable_iff_vanishing_norm.mpr
    intro ε hε
    obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hs (ε^2) (sq_pos_of_pos hε)
    refine ⟨S,fun T ht => ?_⟩
    have lt := (Real.le_norm_self _).trans_lt (hS T ht)
    rw [← B.norm_series] at lt
    by_contra! hi
    exact lt.not_ge (pow_le_pow_left₀ hε.le hi 2)
  have h' : HasSum (fun i => B.coeff x i • B.basis i) x := B.load_limit x
  have hh := B.inc.hasSum h.hasSum
  simp only [map_smul,B.image] at hh
  exact ⟨_,hh.unique h'⟩

end Base

end NonLocalLib.Application.I6.Graded
