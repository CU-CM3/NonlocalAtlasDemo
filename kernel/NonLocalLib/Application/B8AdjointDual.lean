module

public import NonLocalLib.Application.B7FlowTrace
public import NonLocalLib.Application.B7FlowEvolution
public import NonLocalLib.Kernel.JumpBilinear
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
public import NonLocalLib.Application.B8AdjointSplit
public import NonLocalLib.Application.B8AdjointUniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · an auxiliary evolution on the orthogonal graph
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

omit [CompleteSpace V] in
theorem past_neg (u : Paths T V) (t : ℝ) :
    past (-u) t = -past u t := by
  rw [past,past,← integral_neg]
  exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_neg u))

theorem dual (J : V →L[ℝ] Y) (P : V →L[ℝ] H)
    (hs : ∀ z, ‖z‖^2 = ‖P z‖^2 + ‖J z‖^2) (y : Y) (T : ℝ) :
    ∃ u : Paths T V, ∃ B : ℝ, ∀ᵐ t ∂clock T, ‖J (u t)‖^2 ≤ B ∧
      ∀ w : V, ⟪J (u t),J w⟫ = ⟪y,J w⟫ - ⟪past (lift T P u) t,P w⟫ := by
  obtain ⟨u,hu,_⟩ := existence (local_gram P T) zero_lt_one (coercive J P hs T) y 0
  rw [zero_sub] at hu
  refine ⟨u,‖y‖^2+(‖u‖^2+‖-lift T (gram P) u‖^2),?_⟩
  filter_upwards [component_bound hu,hu] with t hb he
  refine ⟨hb,?_⟩
  intro w
  rw [past_neg,lift_past] at he
  rw [← gram_pair,he,inner_add_left,inner_neg_left,adjoint_inner_left,gram_pair,lift_past,
    sub_eq_add_neg]

end NonLocalLib.Application.B8.Adjoint
