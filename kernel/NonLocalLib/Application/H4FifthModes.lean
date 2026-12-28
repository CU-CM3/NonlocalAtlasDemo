module

public import NonLocalLib.Application.H4FifthGraphLaplace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Absolute eigenfunction coefficients as an ℓ¹ vector
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Modes
variable {μ : ℕ → ℝ} {a b : ℕ → ℝ} {r t : ℝ}

/-- A vector of all modal contributions at one spatial point. -/
abbrev V := lp (fun _ : ℕ => ℝ) 1

def seq (a : ℕ → ℝ) (ha : Summable (fun n => |a n|)) : V :=
  ⟨a,memℓp_gen (by simpa using ha)⟩

theorem series (x : V) : HasSum (fun n => |x n|) ‖x‖ := by
  simpa using (lp.hasSum_norm (p:=1) (by simp) x)

theorem signed (x : V) : Summable (fun n => x n) :=
  .of_norm (by simpa only [Real.norm_eq_abs] using (series x).summable)

def proj (n : ℕ) : V →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x : V => x n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by rw [one_mul]; exact lp.norm_apply_le_norm one_ne_zero x n)

def total : V →L[ℝ] ℝ := lp.tsumCLM (𝕜:=ℝ) (α:=ℕ) (E:=ℝ)

theorem total_series (x : V) : HasSum (fun n => x n) (total x) := (signed x).hasSum

def multiply (m : ℕ → ℝ) (hm : ∀ n, |m n| ≤ 1) : V →L[ℝ] V := by
  have hb (x : V) (n : ℕ) : |m n * x n| ≤ |x n| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hm n)
  have hi (x : V) : Summable (fun n => |m n * x n|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hb x) (series x).summable
  let L : V →ₗ[ℝ] V := {
    toFun := fun x => seq (fun n => m n*x n) (hi x)
    map_add' := by
      intro x y
      apply lp.ext
      funext n
      exact mul_add _ _ _
    map_smul' := by
      intro c x
      apply lp.ext
      funext n
      exact mul_left_comm (m n) c (x n) }
  refine L.mkContinuous 1 fun x => ?_
  rw [one_mul]
  exact hasSum_le (hb x) (series (L x)) (series x)

theorem multiply_bound (m : ℕ → ℝ) (hm : ∀ n, |m n| ≤ 1) : ‖multiply m hm‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply hasSum_le _ (series (multiply m hm x)) (series x)
  intro n
  change |m n * x n| ≤ |x n|
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hm n)

#print axioms multiply_bound

end Modes

end NonLocalLib.Application.H4.Fifth
