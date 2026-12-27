module

public import NonLocalLib.Application.B7FlowLoads
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Dual forcing, variational equation and full W estimate

Equation tests the continuous representative against each fixed spatial test.
Controlled also exhibits its square-integrable dual derivative and estimates the
norm of the pair, as in the definition of W on pp. 21–22.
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


def Equation (J : V →L[ℝ] H) (E : ℝ → V → V → ℝ)
    (x : H) (f : Paths T (StrongDual ℝ V)) (u : Paths T V) :=
  Weak J x u (fun t v => f t v - E t (u t) v)

def Controlled (J : V →L[ℝ] H) (x : H) (u : Paths T V) (b : ℝ) :=
  ∃ a : Paths T (StrongDual ℝ V), Weak J x u (fun t v => a t v) ∧ √(‖u‖^2 + ‖a‖^2) ≤ b

theorem variational (ht : 0 < T) (hj : Function.Injective J) (hx : x ∈ closure (range J))
    (B : Family V M) (hm : 0 < m)
    (h : ∀ t u, m*‖u‖^2 - L*‖J u‖^2 ≤ ⟪B.op t u,u⟫)
    {E : ℝ → V → V → ℝ} (hE : ∀ t w v, ⟪B.op t w,v⟫ = E t w v)
    (f : Paths T (StrongDual ℝ V)) :
    ∃ u : Paths T V, Equation J E x f u ∧
      Controlled J x u ((1+(1+M)*cost T m L) * (‖f‖+‖x‖)) ∧
      ∀ w, Equation J E x f w → w = u := by
  obtain ⟨g,hg,he⟩ := forcing f
  have eq (w : Paths T V) : Equation J E x f w ↔ Primitive J x w (g - B.operator T w) := by
    apply weak_iff ht hj hx
    intro v
    filter_upwards [he,Lp.coeFn_sub g (B.operator T w),B.op_ae w] with t h₀ h₁ h₂
    rw [h₁,Pi.sub_apply,h₂,real_inner_comm _ v,inner_sub_left,h₀,hE]
  obtain ⟨u,hu,hb,hew⟩ := evolution hj (B.local_op T) hm (B.garding h T) (B.op_bound T) x g
  obtain ⟨a,ha,hn⟩ := derivative ht hj hx hu
  refine ⟨u,(eq u).mpr hu,⟨a,ha,?_⟩,fun w hw => hew w ((eq w).mp hw)⟩
  rw [hn,← hg]
  exact hb

#print axioms variational

end NonLocalLib.Application.B7.Flow
