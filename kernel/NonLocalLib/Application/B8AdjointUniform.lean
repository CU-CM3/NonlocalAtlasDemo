module

public import NonLocalLib.Application.B7FlowTrace
public import NonLocalLib.Application.B7FlowEvolution
public import NonLocalLib.Kernel.JumpBilinear
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · a bound for the evolving component even with noninjective observation
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Adjoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.B7.Flow
open ContinuousLinearMap

variable {V H Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {T : ℝ}

theorem contracted (J : V →L[ℝ] H) (n : ℕ) (u : Paths T V) :
    ‖lift T (smooth J n) u‖ ≤ ‖u‖ := by
  rw [← one_mul ‖u‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [lift_ae (smooth J n) u] with t he
  rw [he,one_mul]
  exact smooth_le J n _

/-- Only the observed component needs a uniform bound. Each observed
value already belongs to the range of J, so no density assumption enters. -/
theorem component_bound {J : V →L[ℝ] H} {x : H} {u d : Paths T V}
    (h : Primitive J x u d) :
    ∀ᵐ t ∂clock T, ‖J (u t)‖^2 ≤ ‖x‖^2 + (‖u‖^2+‖d‖^2) := by
  filter_upwards [h] with t ht
  have hc := smoothH_tendsto J (subset_closure (show J (u t) ∈ range J from ⟨u t,rfl⟩))
  apply le_of_tendsto (hc.norm.pow 2)
  refine .of_forall fun n => ?_
  have he := h.regular_energy (resolvent J n) (fun v => (resolve_comm J n v).symm) t
  rw [← ht] at he
  exact he.trans (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (regular_bound J n x).1 2)
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (contracted J n u) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (contracted J n d) 2)))

end NonLocalLib.Application.B8.Adjoint
