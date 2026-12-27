module

public import NonLocalLib.Application.B7FlowGram
public import NonLocalLib.Kernel.Variational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Resolvents of the pivot Gram operator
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

def tiny (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem tiny_pos (n : ℕ) : 0 < tiny n := by unfold tiny; positivity
theorem tiny_tends : Tendsto tiny atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def perturbed (J : V →L[ℝ] H) (n : ℕ) : V →L[ℝ] V →L[ℝ] ℝ :=
  (innerSL ℝ).comp (gram J) + tiny n • innerSL ℝ

theorem perturbed_coercive (J : V →L[ℝ] H) (n : ℕ) : IsCoercive (perturbed J n) := by
  refine ⟨tiny n,tiny_pos n,fun v => ?_⟩
  rw [mul_assoc,← sq]
  change tiny n * ‖v‖^2 ≤ ⟪gram J v,v⟫ + tiny n * ⟪v,v⟫
  rw [gram_diag,real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

def resolvent (J : V →L[ℝ] H) (n : ℕ) : V →L[ℝ] V :=
  (NonLocalLib.Kernel.Variational.solve (perturbed J n) (perturbed_coercive J n)).comp (innerSL ℝ)

theorem resolve (J : V →L[ℝ] H) (n : ℕ) (v w : V) :
    ⟪J (resolvent J n v),J w⟫ + tiny n * ⟪resolvent J n v,w⟫ = ⟪v,w⟫ := by
  rw [← gram_pair]
  exact NonLocalLib.Kernel.Variational.solve_apply _ (perturbed_coercive J n) (innerSL ℝ v) w

theorem resolve_eq (J : V →L[ℝ] H) (n : ℕ) (v : V) :
    gram J (resolvent J n v) + tiny n • resolvent J n v = v := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_add_left,real_inner_smul_left,gram_pair,resolve]

theorem resolve_sym (J : V →L[ℝ] H) (n : ℕ) (v w : V) :
    ⟪resolvent J n v,w⟫ = ⟪v,resolvent J n w⟫ := by
  rw [real_inner_comm w,← resolve J n w,← resolve J n v (resolvent J n w)]
  rw [real_inner_comm (J (resolvent J n v)),real_inner_comm (resolvent J n v)]

theorem resolve_comm (J : V →L[ℝ] H) (n : ℕ) (v : V) :
    resolvent J n (gram J v) = gram J (resolvent J n v) := by
  apply ext_inner_right ℝ
  intro w
  rw [resolve_sym,← gram_symmetric J v]
  have h₁ := resolve_eq J n v
  have h₂ := resolve_eq J n w
  rw [eq_sub_iff_add_eq.mpr h₁,eq_sub_iff_add_eq.mpr h₂,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,resolve_sym]

end NonLocalLib.Application.B7.Flow
