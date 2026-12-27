module

public import NonLocalLib.Application.B7FlowRepresentation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · The pivot map and the adjoint time test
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


def gram (J : V →L[ℝ] H) : V →L[ℝ] V := (adjoint J).comp J

theorem gram_pair (J : V →L[ℝ] H) (u v : V) : ⟪gram J u,v⟫ = ⟪J u,J v⟫ :=
  adjoint_inner_left J v (J u)

theorem gram_symmetric (J : V →L[ℝ] H) (u v : V) : ⟪u,gram J v⟫ = ⟪gram J u,v⟫ := by
  rw [real_inner_comm,gram_pair,gram_pair,real_inner_comm]

theorem gram_diag (J : V →L[ℝ] H) (u : V) : ⟪gram J u,u⟫ = ‖J u‖^2 := by
  rw [gram_pair,real_inner_self_eq_norm_sq]

theorem gram_paths (J : V →L[ℝ] H) (u v : Paths T V) :
    ⟪lift T (gram J) u,v⟫ = ⟪lift T J u,lift T J v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lift_ae (gram J) u,lift_ae J u,lift_ae J v] with t ht hu hv
  rw [ht,hu,hv,gram_pair]

def fixed (T : ℝ) (x : V) : Paths T V := (memLp_const x).toLp _

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem fixed_ae (x : V) : ∀ᵐ t ∂clock T, fixed T x t = x :=
  (memLp_const x).coeFn_toLp

theorem fixed_pair (x : V) (w : Paths T V) : ⟪fixed T x,w⟫ = ⟪x,total w⟫ := by
  rw [real_inner_comm,L2.inner_def,real_inner_comm _ x,← const_pair]
  apply integral_congr_ae
  filter_upwards [fixed_ae (T := T) x] with t ht
  rw [ht]

def row (J : V →L[ℝ] H) (A : Paths T V →L[ℝ] Paths T V) : Paths T V →ₗ[ℝ] Paths T V :=
  (lift T (gram J)).toLinearMap + (adjoint A).toLinearMap.comp (test T)

def load (J : V →L[ℝ] H) (x : H) (f : Paths T V) : Paths T V →ₗ[ℝ] ℝ :=
  (innerSL ℝ x).toLinearMap.comp (J.toLinearMap.comp (accum T)) +
    (innerSL ℝ f).toLinearMap.comp (test T)

theorem row_pair (J : V →L[ℝ] H) (A : Paths T V →L[ℝ] Paths T V) (u w : Paths T V) :
    ⟪u,row J A w⟫ = ⟪lift T (gram J) u,w⟫ + ⟪A u,right w⟫ := by
  change ⟪u,lift T (gram J) w + adjoint A (right w)⟫ = _
  rw [inner_add_right,adjoint_inner_right,real_inner_comm _ u,gram_paths,gram_paths,
    real_inner_comm (lift T J u)]

theorem row_diag (J : V →L[ℝ] H) (A : Paths T V →L[ℝ] Paths T V) (w : Paths T V) :
    ⟪right w,row J A w⟫ = ‖J (total w)‖^2/2 + ⟪A (right w),right w⟫ := by
  rw [row_pair,gram_paths,real_inner_comm]
  linarith only [lift_pair J w]

end NonLocalLib.Application.B7.Flow
