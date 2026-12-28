module

public import NonLocalLib.Application.H7FifthMild
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Recovery of the weak projected trajectory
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



theorem continuousOperator_value (S : Sectorial T K) (hK : 0 < K) (x : E) :
    continuousOperator S hK x = T x := rfl

include A ha ha'

theorem Mild.defect (h : Mild T α t v x) (ht : 0 < t) :
    T (T (v-x t) - slab α S hK t v) +
      fracI α (fun r => T (v-x r) - slab α S hK r v) t = 0 := by
  have hc := slab_cont A ha ha' S hK
  have hd : ContinuousOn (fun r => v - x r) (Icc 0 t) := continuousOn_const.sub h.cont
  have hj : ContinuousOn (fun r => continuousOperator S hK (v - x r)) (Icc 0 t) :=
    (continuousOperator S hK).continuous.comp_continuousOn hd
  have hi := (hc.clm_apply (continuous_const (y := v))).continuousOn (s := Icc 0 t)
  change T (T (v-x t) - slab α S hK t v) +
    fracI α (fun r => continuousOperator S hK (v-x r) - slab α S hK r v) t = 0
  rw [frac_sub_on ha ht hj hi,frac_linear_on ha ht hd,frac_sub_on ha ht continuousOn_const h.cont,
    frac_constant_on ha ha' ht,frac_apply hc ha ht,continuousOperator_value,map_sub,
    h.law t ⟨ht,le_rfl⟩,map_sub,map_smul,← slab_commute A ha ha' S hK,
    ← slab_left A ha ha' S hK]
  abel

theorem Mild.projected (h : Mild T α t v x) (ht : 0 < t) :
    T (v-x t) = slab α S hK t v := by
  have hc := slab_cont A ha ha' S hK
  have hd : ContinuousOn (fun r => v - x r) (Icc 0 t) := continuousOn_const.sub h.cont
  have hj : ContinuousOn (fun r => continuousOperator S hK (v - x r)) (Icc 0 t) :=
    (continuousOperator S hK).continuous.comp_continuousOn hd
  have hi := (hc.clm_apply (continuous_const (y := v))).continuousOn (s := Icc 0 t)
  apply sub_eq_zero.mp
  exact integrated_zero A ha ha' S ht (hj.sub hi)
    (fun _ hr => Mild.defect A ha ha' S hK (h.restrict hr.2) hr.1) ⟨ht.le,le_rfl⟩

#print axioms Mild.projected

end NonLocalLib.Application.H7.Fifth
