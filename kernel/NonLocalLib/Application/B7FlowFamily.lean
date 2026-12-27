module

public import NonLocalLib.Application.B7FlowWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Bounded measurable operator families acting on time paths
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
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}


structure Family (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (M : ℝ) where
  op : ℝ → V →L[ℝ] V
  meas : ∀ g : ℝ → V, StronglyMeasurable g → StronglyMeasurable fun t => op t (g t)
  nonneg : 0 ≤ M
  bound : ∀ t u, ‖op t u‖ ≤ M * ‖u‖

namespace Family

variable {M : ℝ} (B : Family V M)

theorem mem (u : Paths T V) : MemLp (fun t => B.op t (u t)) 2 (clock T) :=
  (Lp.memLp u).of_le_mul (c := M) (B.meas _ (Lp.stronglyMeasurable u)).aestronglyMeasurable
    (Eventually.of_forall fun t => B.bound t (u t))

def act (u : Paths T V) := (B.mem u).toLp _

theorem act_ae (u : Paths T V) : ∀ᵐ t ∂clock T, B.act u t = B.op t (u t) :=
  (B.mem u).coeFn_toLp

theorem estimate (u : Paths T V) : ‖B.act u‖ ≤ M * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [B.act_ae u] with t h
  rw [h]
  exact B.bound _ _

def operator (T : ℝ) : Paths T V →L[ℝ] Paths T V := by
  refine LinearMap.mkContinuous
    ({toFun := B.act, map_add' := ?_, map_smul' := ?_} :
      Paths T V →ₗ[ℝ] Paths T V) M B.estimate
  · intro u v
    apply Lp.ext
    filter_upwards [B.act_ae (u+v),B.act_ae u,B.act_ae v,Lp.coeFn_add u v,
      Lp.coeFn_add (B.act u) (B.act v)] with t h h₁ h₂ h₃ h₄
    rw [h,h₃,Pi.add_apply,map_add,h₄,Pi.add_apply,h₁,h₂]
  · intro c u
    change B.act (c • u) = c • B.act u
    apply Lp.ext
    filter_upwards [B.act_ae (c • u),B.act_ae u,Lp.coeFn_smul c u,Lp.coeFn_smul c (B.act u)]
      with t h h₁ h₂ h₃
    rw [h,h₂,Pi.smul_apply,map_smul,h₃,Pi.smul_apply,h₁]

theorem op_ae (u : Paths T V) : ∀ᵐ t ∂clock T, B.operator T u t = B.op t (u t) :=
  B.act_ae u

theorem op_bound (T : ℝ) : ‖B.operator T‖ ≤ M :=
  opNorm_le_bound _ B.nonneg B.estimate

theorem local_op (T : ℝ) : Local (B.operator T) := by
  intro L u
  apply Lp.ext
  filter_upwards [B.op_ae (weight L u),B.op_ae u,weight_ae L u,weight_ae L (B.operator T u)]
    with t h h₁ h₂ h₃
  rw [h,h₃,h₂,h₁,map_smul]

end Family

end NonLocalLib.Application.B7.Flow
