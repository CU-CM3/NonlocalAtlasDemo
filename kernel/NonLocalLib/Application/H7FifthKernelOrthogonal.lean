module

public import NonLocalLib.Application.H7FifthTransfer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Orthogonality of the null space to the range of an accretive operator
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}

/-- A null vector is orthogonal to the range even without symmetry. -/
theorem kernel_orthogonal (S : Sectorial T K) (hK : 0 < K)
    {k : E} (hk : T k = 0) (y : E) : inner ℂ k (T y) = 0 := by
  have hp (v : E) : 0 ≤ (inner ℂ (T v) v).re :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (S v)) hK
  have h : inner ℂ (T y) k = 0 := by
    by_contra hn
    have hh := hp (y - ((inner ℂ (T y) y + 1) / inner ℂ (T y) k) • k)
    rw [map_sub,map_smul,hk,smul_zero,sub_zero,inner_sub_right,inner_smul_right,
      div_mul_cancel₀ _ hn] at hh
    norm_num at hh
  exact inner_eq_zero_symm.mp h

def nullTest (k : E) : E →L[ℂ] E := (innerSL ℂ k).smulRight k

theorem nullTest_range (S : Sectorial T K) (hK : 0 < K)
    {k : E} (hk : T k = 0) (y : E) : nullTest k (T y) = 0 := by
  change inner ℂ k (T y) • k = 0
  rw [kernel_orthogonal S hK hk,zero_smul]

theorem nullTest_self {k : E} (h : nullTest k k = 0) : k = 0 := by
  change inner ℂ k k • k = 0 at h
  rcases smul_eq_zero.mp h with h|h
  · simpa using h
  · exact h

#print axioms kernel_orthogonal
#print axioms nullTest_self

end NonLocalLib.Application.H7.Fifth
