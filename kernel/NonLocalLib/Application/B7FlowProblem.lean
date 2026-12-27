module

public import NonLocalLib.Application.B7FlowFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · From pointwise form bounds to a unique solution of the variational problem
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


namespace Family

variable (B : Family V M)

omit [CompleteSpace V] [CompleteSpace H] in
theorem garding (h : ∀ t u, m*‖u‖^2 - L*‖J u‖^2 ≤ ⟪B.op t u,u⟫) (T : ℝ) :
    Garding J (B.operator T) m L := by
  intro z
  have hi := L2.integrable_inner (𝕜 := ℝ) z z
  have hj := L2.integrable_inner (𝕜 := ℝ) (lift T J z) (lift T J z)
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    L2.inner_def,L2.inner_def,L2.inner_def,← integral_const_mul,← integral_const_mul,
    ← integral_sub (hi.const_mul _) (hj.const_mul _)]
  apply integral_mono_ae ((hi.const_mul _).sub (hj.const_mul _)) (L2.integrable_inner _ _)
  filter_upwards [B.op_ae z,lift_ae J z] with t ht he
  rw [Pi.sub_apply,ht,he,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  exact h _ _

theorem formulation (ht : 0 < T) (hj : Function.Injective J) (hx : x ∈ closure (range J))
    {E : ℝ → V → V → ℝ} (hE : ∀ t w v, ⟪B.op t w,v⟫ = E t w v)
    (f u : Paths T V) :
    Weak J x u (fun t v => ⟪f t,v⟫ - E t (u t) v) ↔ Primitive J x u (f - B.operator T u) := by
  apply weak_iff ht hj hx
  intro v
  filter_upwards [Lp.coeFn_sub f (B.operator T u),B.op_ae u] with t hs he
  rw [hs,Pi.sub_apply,he,real_inner_comm _ v,inner_sub_left,hE]

theorem problem (ht : 0 < T) (hj : Function.Injective J) (hx : x ∈ closure (range J))
    (hm : 0 < m) (h : ∀ t u, m*‖u‖^2 - L*‖J u‖^2 ≤ ⟪B.op t u,u⟫)
    {E : ℝ → V → V → ℝ} (hE : ∀ t w v, ⟪B.op t w,v⟫ = E t w v)
    (f : Paths T V) :
    ∃ u : Paths T V, Weak J x u (fun t v => ⟪f t,v⟫ - E t (u t) v) ∧
      (∃ d, Primitive J x u d ∧ wNorm u d ≤ (1+(1+M)*cost T m L) * (‖f‖+‖x‖)) ∧
      ∀ w : Paths T V, Weak J x w (fun t v => ⟪f t,v⟫ - E t (w t) v) → w = u := by
  obtain ⟨u,hu,hb,he⟩ := evolution hj (B.local_op T) hm (B.garding h T) (B.op_bound T) x f
  exact ⟨u,(B.formulation ht hj hx hE f u).mpr hu,⟨_,hu,hb⟩,
    fun w hw => he w ((B.formulation ht hj hx hE f w).mp hw)⟩

#print axioms problem
end Family

end NonLocalLib.Application.B7.Flow
