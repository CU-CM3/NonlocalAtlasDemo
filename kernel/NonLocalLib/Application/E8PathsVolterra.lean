module

public import NonLocalLib.Application.B7FlowTrace
public import NonLocalLib.Application.B7FlowEvolution
public import NonLocalLib.Application.B7FlowFactor
public import NonLocalLib.Kernel.MintyStepStair
public import NonLocalLib.Kernel.AscendingContract
public import NonLocalLib.Application.E8PathsBounds
public import NonLocalLib.Application.E8PathsAdmissible
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Monotonicity of the integrated operator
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

omit [CompleteSpace X] in
theorem left_sub (u v : Paths T X) : left (u-v) = left u-left v := by
  apply Lp.ext
  filter_upwards [left_ae (u-v),Lp.coeFn_sub (left u) (left v),left_ae u,left_ae v]
    with t h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.sub_apply,h₃,h₄,past,past,past,← integral_sub
    (path_int u).integrableOn (path_int v).integrableOn]
  exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_sub u v))

omit [CompleteSpace X] in
theorem left_continuous (ht : 0 < T) : Continuous (left : Paths T X → Paths T X) := by
  apply LipschitzWith.continuous (K := ⟨T,ht.le⟩)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm,← left_sub]
  have he := bounded ht (left (u-v)) (mul_nonneg (Real.sqrt_nonneg T) (norm_nonneg (u-v)))
    ((left_ae (u-v)).mono fun t h => by rw [h]; exact past_le ht _ _)
  rwa [← mul_assoc,Real.mul_self_sqrt ht.le] at he

def operator (T : ℝ) (hl : LipschitzWith L F) (h₀ : F 0 = 0) (u : Paths T X) :=
  hl.compLp h₀ u + left u

omit [CompleteSpace X] in
theorem continuous (ht : 0 < T) (hl : LipschitzWith L F) (h₀ : F 0 = 0) :
    Continuous (operator T hl h₀) :=
  (hl.continuous_compLp h₀).add (left_continuous ht)

theorem monotone (T : ℝ) (hm : Ordered F) (hl : LipschitzWith L F) (h₀ : F 0 = 0) :
    Ordered (operator T hl h₀) := by
  intro u v
  rw [operator,operator,add_sub_add_comm,inner_add_right,← left_sub]
  have hp : 0 ≤ ⟪u-v,left (u-v)⟫ := by
    linarith only [past_pair (u-v),sq_nonneg ‖total (u-v)‖]
  exact add_nonneg (order_lift hm hl h₀ u v) hp

omit [CompleteSpace X] in
theorem operator_ae (T : ℝ) (hl : LipschitzWith L F) (h₀ : F 0 = 0) (u : Paths T X) :
    ∀ᵐ t ∂clock T, operator T hl h₀ u t = F (u t) + past u t := by
  filter_upwards [Lp.coeFn_add (hl.compLp h₀ u) (left u),hl.coeFn_compLp h₀ u,left_ae u]
    with t h₁ h₂ h₃
  rw [operator,h₁,Pi.add_apply,h₂,h₃]
  rfl

end NonLocalLib.Application.E8.Paths
