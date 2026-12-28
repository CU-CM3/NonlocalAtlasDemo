module

public import NonLocalLib.Application.H4FifthModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Diagonal Dirichlet evolution on absolute series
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

def multiplier (μ : ℕ → ℝ) (r : ℝ) (n : ℕ) := exp (-μ n * max 0 r)

theorem multiplier_bound (hμ : ∀ n, 0 ≤ μ n) (r : ℝ) (n : ℕ) : |multiplier μ r n| ≤ 1 := by
  rw [multiplier,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hμ _)) (le_max_left _ _)

def heatFlow (μ : ℕ → ℝ) (hμ : ∀ n, 0 ≤ μ n) (r : ℝ) : V →L[ℝ] V :=
  multiply _ (multiplier_bound hμ r)

theorem component (hμ : ∀ n, 0 ≤ μ n) (x : V) (r : ℝ) (n : ℕ) :
    heatFlow μ hμ r x n = multiplier μ r n * x n := rfl

theorem component_nonneg (hμ : ∀ n, 0 ≤ μ n) (x : V) (hr : 0 ≤ r) (n : ℕ) :
    heatFlow μ hμ r x n = exp (-μ n*r) * x n := by
  rw [component,multiplier,max_eq_right hr]

theorem heat_cont (hμ : ∀ n, 0 ≤ μ n) (x : V) : Continuous (orbit (heatFlow μ hμ) x) := by
  have hc (r : ℝ) : Continuous (fun s => dist (heatFlow μ hμ s x) (heatFlow μ hμ r x)) := by
    have he : (fun s => dist (heatFlow μ hμ s x) (heatFlow μ hμ r x)) =
        fun s => ∑' n, |multiplier μ s n * x n - multiplier μ r n * x n| := by
      funext s
      rw [dist_eq_norm]
      exact (series _).tsum_eq.symm
    rw [he]
    apply continuous_tsum (f:=fun n s => |multiplier μ s n * x n - multiplier μ r n * x n|)
      (fun n => by unfold multiplier; fun_prop) ((series x).summable.mul_left 2)
    intro n s
    rw [Real.norm_eq_abs,abs_abs,two_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (multiplier_bound hμ s _))
      (mul_le_of_le_one_left (abs_nonneg _) (multiplier_bound hμ r _))
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simpa only [ContinuousAt,dist_self,orbit] using (hc t).continuousAt (x:=t)

theorem action (hμ : ∀ n, 0 ≤ μ n) : Action (heatFlow μ hμ) := by
  refine ⟨?_,?_,heat_cont hμ,1,zero_le_one,fun r => multiply_bound _ (multiplier_bound hμ r)⟩
  · intro x
    apply lp.ext
    funext n
    rw [component_nonneg hμ _ le_rfl,mul_zero,exp_zero,one_mul]
  intro r hr t ht x
  apply lp.ext
  funext n
  rw [component_nonneg hμ _ (add_nonneg hr ht),component_nonneg hμ _ hr,
    component_nonneg hμ _ ht,mul_add,exp_add,mul_assoc]

#print axioms action

end Modes

end NonLocalLib.Application.H4.Fifth
