module

public import NonLocalLib.Application.B7FlowResolvent
public import NonLocalLib.Application.B7FlowCoercive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Resolvent estimates on the two sides of the pivot
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}

variable {m L M : ℝ} {J : V →L[ℝ] H} {A : Paths T V →L[ℝ] Paths T V}


def smooth (J : V →L[ℝ] H) (n : ℕ) : V →L[ℝ] V := (resolvent J n).comp (gram J)
def smoothH (J : V →L[ℝ] H) (n : ℕ) : H →L[ℝ] H :=
  J.comp ((resolvent J n).comp (adjoint J))

theorem smooth_eq (J : V →L[ℝ] H) (n : ℕ) (v : V) :
    smooth J n v + tiny n • resolvent J n v = v := by
  rw [smooth,comp_apply,resolve_comm,resolve_eq]

theorem positive (J : V →L[ℝ] H) (n : ℕ) (v : V) :
    0 ≤ ⟪v,resolvent J n v⟫ := by
  rw [← resolve J n v (resolvent J n v),real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have := tiny_pos n
  positivity

theorem smooth_le (J : V →L[ℝ] H) (n : ℕ) (v : V) : ‖smooth J n v‖ ≤ ‖v‖ := by
  have h : ‖smooth J n v‖^2 ≤ ⟪v,smooth J n v⟫ := by
    have he := congrArg (fun y => ⟪y,smooth J n v⟫) (smooth_eq J n v)
    rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_smul_left] at he
    rw [← he]
    apply le_add_of_nonneg_right
    apply mul_nonneg (tiny_pos n).le
    rw [smooth,comp_apply,resolve_comm,gram_symmetric,gram_diag]
    exact sq_nonneg _
  rcases (norm_nonneg (smooth J n v)).eq_or_lt with he|he
  · exact he.ge.trans (norm_nonneg _)
  apply le_of_mul_le_mul_right _ he
  rw [← sq]
  exact h.trans (real_inner_le_norm _ _)

theorem regular_bound (J : V →L[ℝ] H) (n : ℕ) (x : H) :
    ‖smoothH J n x‖ ≤ ‖x‖ ∧
    tiny n * ‖resolvent J n (adjoint J x)‖^2 ≤ ‖x‖^2 := by
  have he := resolve J n (adjoint J x) (resolvent J n (adjoint J x))
  rw [adjoint_inner_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  change ‖smoothH J n x‖^2 + _ = ⟪x,smoothH J n x⟫ at he
  have hb := real_inner_le_norm x (smoothH J n x)
  have h := tiny_pos n
  constructor
  · rcases (norm_nonneg (smoothH J n x)).eq_or_lt with ht|ht
    · exact ht.ge.trans (norm_nonneg _)
    apply le_of_mul_le_mul_right _ ht
    nlinarith only [he,hb,mul_nonneg h.le (sq_nonneg ‖resolvent J n (adjoint J x)‖)]
  nlinarith only [he,hb,sq_nonneg (‖x‖-‖smoothH J n x‖),sq_nonneg ‖smoothH J n x‖,sq_nonneg ‖x‖]

theorem image_bound (J : V →L[ℝ] H) (n : ℕ) (v : V) :
    ‖smoothH J n (J v) - J v‖^2 ≤ tiny n * ‖v‖^2 := by
  have he : smoothH J n (J v) = J (smooth J n v) := rfl
  have hh := resolve J n (gram J v) (smooth J n v - v)
  rw [gram_pair,map_sub] at hh
  change ⟪J (smooth J n v),_⟫ + tiny n * ⟪smooth J n v,_⟫ = _ at hh
  rw [he,← real_inner_self_eq_norm_sq,inner_sub_left]
  simp only [inner_sub_right,real_inner_self_eq_norm_sq] at hh ⊢
  have ht := mul_le_mul_of_nonneg_left
    ((real_inner_le_norm (smooth J n v) v).trans
      (mul_le_mul_of_nonneg_right (smooth_le J n v) (norm_nonneg _))) (tiny_pos n).le
  linarith only [hh,ht,mul_nonneg (tiny_pos n).le (sq_nonneg ‖smooth J n v‖)]

end NonLocalLib.Application.B7.Flow
