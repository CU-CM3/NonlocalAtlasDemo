module

public import NonLocalLib.Application.H7FifthDomainRates

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Existence for every strong initial datum directly from the transfer family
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
variable (A : Narrow K d θ) (ha : 0 < α) (ha' : α < 1)
  (S : Sectorial T K) (hK : 0 < K)


include A ha ha' in
theorem slab_solution (f : E) (t : ℝ) :
    Mild T α t (T f) (fun r => T f - slab α S hK r f) := by
  have hc := slab_cont A ha ha' S hK
  have h₀ : slab α S hK 0 = 0 :=
    (transfer_decay A ha ha' S hK).causal zero_lt_one le_rfl
  refine ⟨(continuous_const.sub (hc.clm_apply continuous_const)).continuousOn,?_,?_⟩
  · simp [h₀]
  intro r hr
  have he := slab_left A ha ha' S hK r f
  rw [slab_commute A ha ha' S hK] at he
  have hj : ContinuousOn (fun _ => T f) (Icc 0 r) := continuousOn_const
  have hi : ContinuousOn (fun t => slab α S hK t f) (Icc 0 r) :=
    (hc.clm_apply continuous_const).continuousOn
  rw [sub_sub_cancel,frac_sub_on ha hr.1 hj hi,frac_constant_on ha ha' hr.1,
    frac_apply hc ha hr.1]
  exact eq_sub_of_add_eq he

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]

include ha in
theorem real_component (hx : ContinuousOn x (Icc 0 t)) (ht : 0 < t) (L : E →L[ℝ] D) :
    L (fracI α x t) = realFractional α (fun s => L (x s)) t := by
  rw [fracI,← L.integral_comp_comm (frac_int_on ha ht hx),realFractional]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [gamma_pos α hr.1,← Complex.ofReal_div,Complex.coe_smul,map_smul]

#print axioms slab_solution
#print axioms real_component

end NonLocalLib.Application.H7.Fifth
