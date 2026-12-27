module

public import NonLocalLib.Application.B7FlowChange
public import NonLocalLib.Application.B7FlowPositive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Transfer between a Gårding form and its coercive shift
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

variable {u d : Paths T V} {x : H}


def shifted (J : V →L[ℝ] H) (L : ℝ) (A : Paths T V →L[ℝ] Paths T V) :=
  A + L • lift T (gram J)

def Local (A : Paths T V →L[ℝ] Paths T V) :=
  ∀ L u, A (weight L u) = weight L (A u)

theorem damp (ha : Local A) {f : Paths T V} (hu : Primitive J x u (f-A u)) (L : ℝ) :
    Primitive J x (weight (-L) u) (weight (-L) f - shifted J L A (weight (-L) u)) := by
  apply hu.change
  let g := weight (-L) u
  filter_upwards [Lp.coeFn_sub (weight (-L) f) (shifted J L A g),
    Lp.coeFn_add (A g) (L • lift T (gram J) g),Lp.coeFn_smul L (lift T (gram J) g),
    weight_ae (-L) f,weight_ae (-L) u,weight_ae (-L) (A u),
    lift_ae (gram J) g,Lp.coeFn_sub f (A u)] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [h₁,Pi.sub_apply,shifted,add_apply,smul_apply,h₂,Pi.add_apply,h₃,Pi.smul_apply,
    h₇,h₄,h₈,Pi.sub_apply,show A g = _ from ha (-L) u,h₆,show g t = _ from h₅,map_smul]
  simp only [neg_smul,smul_add,smul_sub,smul_neg,smul_comm L (exp _)]
  abel

theorem undamp (ha : Local A) {f : Paths T V}
    (hu : Primitive J x u (weight (-L) f - shifted J L A u)) :
    Primitive J x (weight L u) (f - A (weight L u)) := by
  apply hu.change
  rw [ha L u]
  filter_upwards [Lp.coeFn_sub f (weight L (A u)),weight_ae L (A u),
    Lp.coeFn_sub (weight (-L) f) (shifted J L A u),
    Lp.coeFn_add (A u) (L • lift T (gram J) u),Lp.coeFn_smul L (lift T (gram J) u),
    weight_ae (-L) f,lift_ae (gram J) u] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁,Pi.sub_apply,h₂,h₃,Pi.sub_apply,shifted,add_apply,smul_apply,
    h₄,Pi.add_apply,h₅,Pi.smul_apply,h₆,h₇]
  rw [smul_add,smul_sub,smul_smul (exp _) (exp _),← exp_add,neg_mul,add_neg_cancel,exp_zero,one_smul,
    smul_add]
  abel

end NonLocalLib.Application.B7.Flow
