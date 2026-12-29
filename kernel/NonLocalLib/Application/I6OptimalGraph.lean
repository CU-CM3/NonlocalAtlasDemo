module
public import NonLocalLib.Application.I6OptimalResponse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · the filtered control commutes with the weak elliptic inverse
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


variable [CompleteSpace H] [CompleteSpace E] (D : Slab B E s Y)

theorem filter_half (x : H) : ‖D.filterOp x‖ ≤ 1/2 * ‖x‖ := by
  apply Base.sob.norm (B := B)
  apply (B.at_zero x).transfer _ (by norm_num : (0:ℝ) ≤ 1/2)
  intro i
  have hm := half_segment (value_nonneg D.order (B.e_pos i) (left_mem_Icc.mpr D.height.le))
  rw [Real.rpow_zero,one_mul,one_mul,D.filter_coeff,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.1 hm.2 2) (sq_nonneg _)

variable [CompleteSpace F]

theorem weak_coeff (B : Base H F) (x : H) (i : ℕ) :
    ⟪B.basis i,B.inc (B.inc.adjoint x)⟫ = ⟪B.basis i,x⟫ / B.e i := by
  rw [eq_div_iff (B.e_pos i).ne',mul_comm,← B.weak,real_inner_comm,
    B.inc.adjoint_inner_left,B.image,real_inner_comm]

theorem filter_commute (x : H) :
    D.filterOp (B.inc (B.inc.adjoint x)) = B.inc (B.inc.adjoint (D.filterOp x)) := by
  apply coeff_ext B.basis
  intro i
  rw [D.filter_coeff,weak_coeff,weak_coeff,D.filter_coeff,mul_div_assoc]

-- claim: I6-t5-16@1
/-- Exact reference control for unit penalty and a desired trace in
the weak elliptic domain. If the admissible box contains every weak
solution with load of norm at most half that of g, then it contains
the filtered control at every height. The load bound is uniform in Y. -/
theorem filter_minimum (g : H) (K : Set H)
    (ok : ∀ z, ‖z‖ ≤ 1/2 * ‖g‖ → B.inc (B.inc.adjoint z) ∈ K) :
    let x := B.inc (B.inc.adjoint g)
    let r := D.filterOp x
    let J := NonLocalLib.Kernel.Optimality.cost (state D.J) x 1
    r ∈ K ∧ IsMinOn J K r ∧ (∀ w ∈ K, IsMinOn J K w → w = r) ∧
      ∃ z, ‖z‖ ≤ 1/2 * ‖g‖ ∧ B.inc (B.inc.adjoint z) = r := by
  intro x r J
  have eq : r = B.inc (B.inc.adjoint (D.filterOp g)) := D.filter_commute g
  have hm : r ∈ K := eq.symm ▸ ok _ (D.filter_half g)
  have stat : Stationary (state D.J) x 1 K r := by
    intro v _
    have sym (p q : H) : ⟪state D.J p,q⟫ = ⟪p,state D.J q⟫ := Mesh.symmetric D.J p q
    rw [← sym,one_mul,← inner_add_left]
    have hh : state D.J (state D.J r - x) + r = 0 := D.filter_normal x
    rw [hh,inner_zero_left]
  have gap (v : H) (hv : v ∈ K) : ‖v-r‖^2 ≤ J v - J r := by
    apply le_trans _ (cost_gap _ _ _ stat hv)
    linarith [sq_nonneg ‖state D.J (v-r)‖]
  refine ⟨hm,?_,?_,_,D.filter_half g,eq.symm⟩
  · intro v hv
    exact sub_nonneg.mp ((sq_nonneg _).trans (gap v hv))
  intro v hv opt
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have t : J v ≤ J r := opt hm
  nlinarith [gap v hv]

#print axioms filter_half
#print axioms weak_coeff
#print axioms filter_commute
#print axioms filter_minimum

end NonLocalLib.Application.I6.Graded.Slab
