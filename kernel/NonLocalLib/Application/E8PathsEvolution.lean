module

public import NonLocalLib.Application.B7FlowTrace
public import NonLocalLib.Application.B7FlowEvolution
public import NonLocalLib.Application.B7FlowFactor
public import NonLocalLib.Kernel.MintyStepStair
public import NonLocalLib.Kernel.AscendingContract
public import NonLocalLib.Application.E8PathsApproximation
public import NonLocalLib.Application.B8AdjointDual
public import NonLocalLib.Application.B8AdjointTrajectory
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Pressure evolution from the integrated equation
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Paths

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.B7.Flow
open NonLocalLib.Kernel NonLocalLib.Kernel.MintyStep

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {F : X → X} {L : ℝ≥0} {K T : ℝ} {S : Set X} {x y : X}

open NonLocalLib.Application.B8.Adjoint

theorem pressure (ht : 0 < T) (hm : Ordered F) (hl : LipschitzWith L F) (h₀ : F 0 = 0)
    (hc : IsClosed S) (hv : Convex ℝ S) (hs : Stable F S) (hx : x ∈ S) :
    ∃ p : Paths T X, ‖p‖ ≤ Real.sqrt T * ‖x‖ ∧
      ∀ᵐ t ∂clock T, p t ∈ S ∧ F (p t) + past p t = F x := by
  choose q hq hb he using fun n => approximate ht hm hl h₀ hs hx (tiny_pos n)
  have ha : Tendsto (fun n => operator T hl h₀ (q n)) atTop (𝓝 (fixed T (F x))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) he
    simpa using (tiny_tends.mul_const ‖x‖).const_mul (Real.sqrt T)
  obtain ⟨p,hp,hp',hf⟩ := solve (continuous ht hl h₀) (monotone T hm hl h₀)
    (closed T hc) (convex T hv) q hq hb ha
  refine ⟨p,hp',?_⟩
  filter_upwards [hp,operator_ae T hl h₀ p,fixed_ae (T := T) (F x)] with t h₁ h₂ h₃
  exact ⟨h₁,by rw [← h₂,hf,h₃]⟩

theorem evolution_on (ht : 0 < T) (hm : Ordered F) (hl : LipschitzWith L F) (h₀ : F 0 = 0)
    (hc : IsClosed S) (hv : Convex ℝ S) (hs : Stable F S) (hx : x ∈ S) :
    ∃ u v : ℝ → X, u 0 = F x ∧ Ascending.Path T u v ∧ MemLp v 2 (clock T) ∧
      (∀ᵐ t ∂clock T, -v t ∈ S ∧ F (-v t) = u t) ∧
      ∀ t ∈ Icc 0 T, ‖u t-F x‖ ≤ T*‖x‖ := by
  obtain ⟨p,hp,he⟩ := pressure ht hm hl h₀ hc hv hs hx
  refine ⟨track (F x) (-p),⇑(-p),start _ _,trajectory ht _ _,Lp.memLp _,?_,?_⟩
  · filter_upwards [he,Lp.coeFn_neg p] with t he' ht'
    rw [ht',Pi.neg_apply,neg_neg,track,past_neg,← sub_eq_add_neg]
    exact ⟨he'.1,eq_sub_of_add_eq he'.2⟩
  · intro t _
    rw [track,add_sub_cancel_left,past_neg,norm_neg]
    have h := (past_le ht p t).trans (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg T))
    rwa [← mul_assoc,Real.mul_self_sqrt ht.le] at h

#print axioms evolution_on

end NonLocalLib.Application.E8.Paths
