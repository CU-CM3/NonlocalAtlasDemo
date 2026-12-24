module

public import NonLocalLib.Kernel.Evolution
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dissipative evolution in a real Hilbert space. -/

public section
namespace NonLocalLib.Kernel.Flow
open Set Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- No division by ‖u‖ is needed. Apply this to a trajectory, its centered
version, a difference of solutions, or an auxiliary field. -/
theorem decay {T β : ℝ} (hT : 0 ≤ T) (u : ℝ → E)
    (hc : ContinuousOn u (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt u v t ∧
      inner ℝ (u t) v ≤ -β * ‖u t‖ ^ 2) :
    ‖u T‖ ≤ exp (-β * T) * ‖u 0‖ := by
  have h := Evolution.integratingFactor hT (fun t => ‖u t‖ ^ 2)
    (fun t => (-β * 2) * t) (hc.norm.pow 2) (continuousOn_const.mul continuousOn_id)
    (mul_zero _) (by
      intro t ht
      obtain ⟨v, hv, he⟩ := hd t ht
      refine ⟨_, -β * 2, hv.norm_sq, ?_, ?_⟩
      · simpa using (hasDerivAt_id' t).const_mul (-β * 2)
      · linarith only [he])
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq (exp _), ← exp_add, mul_comm (exp _),
    show -β * T + -β * T = -β * 2 * T by ring]
  exact h

/-- A forcing estimate on squared energy integrated over a bounded time
interval. The initial projection error, when present, stays explicit. -/
theorem residual {T R : ℝ} (hT : 0 ≤ T) (u : ℝ → E)
    (hc : ContinuousOn u (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt u v t ∧ 2 * inner ℝ (u t) v ≤ R) :
    ‖u T‖ ^ 2 ≤ ‖u 0‖ ^ 2 + R * T := by
  have h := Evolution.integratingFactor hT (fun t => ‖u t‖ ^ 2 - R * t)
    (fun _ => 0) ((hc.norm.pow 2).sub (continuousOn_const.mul continuousOn_id))
    continuousOn_const rfl (by
      intro t ht
      obtain ⟨v, hv, he⟩ := hd t ht
      have hm : HasDerivAt (fun t => R * t) R t := by
        simpa using (hasDerivAt_id' t).const_mul R
      refine ⟨_, 0, hv.norm_sq.fun_sub hm, hasDerivAt_const _ _, ?_⟩
      linarith only [he])
  simpa only [mul_zero, sub_zero, exp_zero, mul_one, sub_le_iff_le_add] using h

end NonLocalLib.Kernel.Flow
