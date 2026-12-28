module

public import NonLocalLib.Application.H4FifthJoint
public import NonLocalLib.Application.H4FifthInput
public import NonLocalLib.Application.H4FifthRelaxBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Joint continuity and uniform control of the subordinated coefficients
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real
namespace Modes
variable {D : Type*} [TopologicalSpace D] {x : D → V} {μ : ℕ → ℝ}
    {f : ℕ → D → ℝ} {u : D → ℝ}

def avg (P : Measure Ω) (U : Ω → ℝ → ℝ) (μ : ℕ → ℝ) (hμ : ∀ n, 0 ≤ μ n)
    (p : ℝ × V) := mix P U (orbit (heatFlow μ hμ) p.2) p.1

theorem relax_abs (H : Stable P U β) (hμ : ∀ n, 0 ≤ μ n) (t : ℝ) (n : ℕ) :
    |relax P U (μ n) t| ≤ 1 := by
  rw [abs_of_nonneg (relax_pos _ _)]
  exact relax_le H (hμ n) t

theorem avg_eq (H : Stable P U β) (hμ : ∀ n, 0 ≤ μ n) :
    avg P U μ hμ = fun p => multiply (fun n => relax P U (μ n) p.1)
      (relax_abs H hμ p.1) p.2 :=
  funext fun p => lp.ext (funext fun n => expansion H hμ p.2 p.1 n)

theorem avg_cont (H : Stable P U β) (hμ : ∀ n, 0 ≤ μ n) : Continuous (avg P U μ hμ) := by
  rw [avg_eq H hμ]
  exact joint_multiplier (relax_abs H hμ) (fun n => (relax_curve H (hμ n)).cont)

theorem avg_norm (H : Stable P U β) (hμ : ∀ n, 0 ≤ μ n) (p : ℝ × V) :
    ‖avg P U μ hμ p‖ ≤ ‖p.2‖ := by
  rw [avg_eq H hμ]
  exact ((multiply _ (relax_abs H hμ p.1)).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (multiply_bound _ (relax_abs H hμ p.1)))

theorem avg_initial (H : Stable P U β) (hμ : ∀ n, 0 ≤ μ n) (x : V) :
    avg P U μ hμ (0,x) = x :=
  (start H.clock _ le_rfl).trans ((action hμ).start _)

theorem avg_zero (H : Stable P U β) (hμ : ∀ n, 0 ≤ μ n) (t : ℝ) :
    avg P U μ hμ (t,0) = 0 := by
  rw [avg_eq H hμ]
  exact map_zero _

#print axioms avg_cont

end Modes

end NonLocalLib.Application.H4.Fifth
