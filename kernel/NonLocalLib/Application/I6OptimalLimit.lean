module
public import NonLocalLib.Application.I6OptimalGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · the same chosen reference state for the two control schemes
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

def fullResponse (B : Base H F) (s : ℝ) (x u : H) : Prop :=
  ∀ i, ⟪B.basis i,u⟫ = traceCoef (1 / (B.e i)^s) * ⟪B.basis i,x⟫

-- claim: I6-t5-10@1
/-- The filtered state approaches the prescribed reference with an
explicit tail. The hypothesis is an equality for the full problem,
independent of the truncated state and of the mesh. -/
theorem filter_tail {x u : H} (he : fullResponse B s x u) :
    ‖u - state D.J (D.filterOp x)‖ ≤ tailFactor s B.c * Real.exp (-(B.c*Y/2)) * ‖x‖ := by
  apply Base.sob.norm (B:=B)
  apply (B.at_zero x).transfer _ (mul_nonneg (tailFactor_pos B.pos _).le (exp_pos _).le)
  intro i
  have h := filter_bound (one_div_pos.mpr (Real.rpow_pos_of_pos (B.e_pos i) s)).le
    (value_nonneg D.order (B.e_pos i) (left_mem_Icc.mpr D.height.le))
  have ht := h.trans (exponential_trace D.order B.pos (B.low i) D.height.le)
  have hq := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hq
  rw [Real.rpow_zero,one_mul,one_mul,inner_sub_right,he i,D.filter_state,← sub_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)

theorem coef_inverse {m : ℝ} (hp : 0 < m) (s : ℝ) (u x : ℝ)
    (he : x = u + u*(m^s)^2) :
    u = traceCoef (1/m^s) * x := by
  have h := Real.rpow_pos_of_pos hp s
  rw [he,traceCoef]
  field_simp
  ring

variable [CompleteSpace F]

/-- Obtain the desired data from three ordinary weak inverse steps.
No H² regularity of the first weak solution is needed. -/
theorem desired_load (B : Base H F) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (f : H) :
    let G := B.inc.comp B.inc.adjoint
    ∃ g : H, fullResponse B s (G g) (G (G (G f))) := by
  intro G
  have hp : 0 < 2-2*s := by linarith [hs.2]
  obtain ⟨W,_,_,c⟩ := diagonal_inverse B.basis (fun i => B.e i ^ (2-2*s))
    (Real.rpow_pos_of_pos (sq_pos_of_pos B.pos) (2-2*s))
    (fun i => Real.rpow_le_rpow (sq_nonneg _) (B.low i) hp.le)
  refine ⟨G (G f) + W f,?_⟩
  intro i
  apply coef_inverse (B.e_pos i)
  have a : (B.e i)^(2-2*s) * ((B.e i)^s)^2 = B.e i ^ 2 := by
    rw [← Real.rpow_mul_natCast (B.e_pos i).le,← Real.rpow_add (B.e_pos i)]
    norm_num
    rw [show 2-2*s + s*2 = (2:ℕ) by push_cast; ring,Real.rpow_natCast]
  have p := B.e_pos i
  have b := Real.rpow_pos_of_pos p (2-2*s)
  rw [map_add,inner_add_right]
  apply congrArg (_ + ·)
  simp only [G,ContinuousLinearMap.comp_apply,weak_coeff,c]
  field_simp
  rw [show 2-2*s = 2*(1-s) by ring] at a
  exact (congrArg (⟪B.basis i,f⟫ * ·) a.symm).trans (mul_assoc _ _ _).symm

#print axioms filter_tail
#print axioms coef_inverse
#print axioms desired_load

end NonLocalLib.Application.I6.Graded.Slab
