module
public import NonLocalLib.Application.I6ModeOptimum
public import NonLocalLib.Application.I6WeakData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · exact filtered response on the full eigenbasis
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Slab
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open NonLocalLib.Kernel.Optimality Real Mesh
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}


theorem filter_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |traceCoef a - traceCoef b| ≤ |a-b| := by
  have p : 0 < 1+a^2 := by positivity
  have q : 0 < 1+b^2 := by positivity
  have t : a+b ≤ (1+a^2)*(1+b^2) := by
    nlinarith [sq_nonneg (a-1),sq_nonneg (b-1),sq_nonneg a,sq_nonneg b,
      mul_nonneg (sq_nonneg a) (sq_nonneg b)]
  have r : traceCoef a - traceCoef b = (a-b)*(a+b) / ((1+a^2)*(1+b^2)) := by
    unfold traceCoef
    field_simp
    ring
  rw [r,abs_div,abs_mul,abs_of_pos (mul_pos p q),abs_of_nonneg (add_nonneg ha hb),
    div_le_iff₀ (mul_pos p q)]
  exact mul_le_mul_of_nonneg_left t (abs_nonneg _)

variable [CompleteSpace H] [CompleteSpace E] (D : Slab B E s Y)
def filterOp (D : Slab B E s Y) : H →L[ℝ] H :=
  (Classical.choose (diagonal_inverse B.basis (fun i => 1+(value s (B.e i) Y 0)^2)
    zero_lt_one (fun _ => le_add_of_nonneg_right (sq_nonneg _)))).comp (state D.J)

theorem filter_coeff (x : H) (i : ℕ) :
    ⟪B.basis i,D.filterOp x⟫ = optimalCoef (value s (B.e i) Y 0) * ⟪B.basis i,x⟫ := by
  have c := (Classical.choose_spec (diagonal_inverse B.basis
    (fun i => 1+(value s (B.e i) Y 0)^2) zero_lt_one
    (fun _ => le_add_of_nonneg_right (sq_nonneg _)))).2.2
  rw [filterOp,ContinuousLinearMap.comp_apply,c,state,ContinuousLinearMap.comp_apply,
    D.coefficient,optimalCoef]
  ring

theorem filter_state (x : H) (i : ℕ) :
    ⟪B.basis i,state D.J (D.filterOp x)⟫ =
      traceCoef (value s (B.e i) Y 0) * ⟪B.basis i,x⟫ := by
  rw [state,ContinuousLinearMap.comp_apply,D.coefficient,D.filter_coeff,traceCoef,optimalCoef]
  ring

theorem filter_normal (x : H) :
    state D.J (state D.J (D.filterOp x)-x) + D.filterOp x = 0 := by
  apply coeff_ext B.basis
  intro i
  rw [inner_add_right,inner_zero_right,show state D.J (state D.J (D.filterOp x)-x) =
    D.J (D.J.adjoint (state D.J (D.filterOp x)-x)) from rfl,D.coefficient,inner_sub_right,
    D.filter_state,D.filter_coeff,traceCoef,optimalCoef]
  have h : 0 < 1 + value s (B.e i) Y 0 ^ 2 := by positivity
  field_simp
  ring

#print axioms filter_bound
#print axioms filter_coeff
#print axioms filter_state
#print axioms filter_normal

end NonLocalLib.Application.I6.Graded.Slab
