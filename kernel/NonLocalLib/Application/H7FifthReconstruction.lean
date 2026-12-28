module

public import NonLocalLib.Application.H7FifthTransform
public import NonLocalLib.Application.H7FifthProjected
public import NonLocalLib.Application.H7FifthKernelOrthogonal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Identification with every continuous weak solution, for both data classes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
variable [CompleteSpace E] {p q a : ℝ} {x y : ℝ → E} {smooth : Bool}
variable (A : Narrow K d θ) (ha : 0 < α) (ha' : α < 1) (S : Sectorial T K)


include A ha ha' S

theorem projected_contour (ht : 0 < t) (v : E) (smooth : Bool) :
    T (fullContour t t⁻¹ θ (exactTime smooth α T (resolve T v))) =
      slab α S (zero_lt_one.trans_le A.size) t (timeTerm smooth T v) := by
  cases smooth
  · exact rough_contour A ha ha' S _ ht v
  · rw [smooth_contour A ha ha' S (zero_lt_one.trans_le A.size) ht]
    exact (slab_commute A ha ha' S _ _ _).symm

theorem test_trajectory (ht : 0 < t) (v : E) (smooth : Bool)
    (L : E →L[ℂ] E) (hL : ∀ y, L (T y) = 0) :
    L (trajectory smooth α t θ T v) = 0 := by
  have hi := time_integrable A (refining_sector A ht 0) ha ha' S v smooth
  rw [trajectory,map_sub,full_linear L hi.1 hi.2]
  apply sub_eq_zero.mpr
  refine (full_unit A ht (L (timeTerm smooth T v))).symm.trans ?_
  apply full_congr A ht
  intro z hz
  rw [constantSymbol,exactTime,map_smul]
  have hc := congrArg L (resolves S (zero_lt_one.trans_le A.size) v _
    (shift_range A ha.le ha'.le hz))
  rw [map_add,map_smul,hL,smul_zero,add_zero] at hc
  cases smooth
  · exact congrArg (fun y => z⁻¹ • y) hc.symm
  · simp only [timeTerm,↓reduceIte,hL]

-- claim: H7-t4-1@1
/-- No contour representation is assumed of the solution. It follows solely
from the integrated equation and numerical range, even for rough data. -/
theorem Mild.reconstruct (ht : 0 < t)
    (h : Mild T α t (timeTerm smooth T v) x) :
    x t = trajectory smooth α t θ T v := by
  let k := x t - trajectory smooth α t θ T v
  have hK := zero_lt_one.trans_le A.size
  have hk : T k = 0 := by
    have he := Mild.projected A ha ha' S hK h ht
    rw [← projected_contour A ha ha' S ht v smooth,map_sub] at he
    unfold k
    rw [trajectory,map_sub,map_sub,← he,sub_sub_cancel,sub_self]
  have hL := nullTest_range S hK hk
  have hx := h.test A ha ha' ht _ hL t ⟨ht.le,le_rfl⟩
  apply sub_eq_zero.mp
  apply nullTest_self
  change nullTest k (x t - trajectory smooth α t θ T v) = 0
  rw [map_sub,hx,test_trajectory A ha ha' S ht v smooth _ hL,sub_zero]

namespace Mild
#print axioms reconstruct
end Mild

end NonLocalLib.Application.H7.Fifth
