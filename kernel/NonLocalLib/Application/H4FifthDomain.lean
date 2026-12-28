module

public import NonLocalLib.Application.H4FifthSemigroup
public import NonLocalLib.Application.H4FifthFractional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Identification of the full domain of the diagonal generator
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

theorem heat_deriv (hμ : ∀ n, 0 ≤ μ n) (x : V) (n : ℕ) (ht : 0 < t) :
    HasDerivAt (fun r => proj n (orbit (heatFlow μ hμ) x r))
      (exp (-μ n*t) * (-μ n*x n)) t := by
  have h := (((hasDerivAt_id' t).const_mul (-μ n)).exp).mul_const (x n)
  rw [mul_one,mul_assoc] at h
  refine h.congr_of_eventuallyEq ?_
  exact (lt_mem_nhds ht).mono fun r hr => component_nonneg hμ x hr.le n

theorem diagonal_lap (hμ : ∀ n, 0 ≤ μ n) (x : V) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    proj n (lap s (orbit (heatFlow μ hμ) x)) = (1/(s+μ n))*x n := by
  have hm : proj n (lap s (orbit (heatFlow μ hμ) x)) =
      lap s (fun r => proj n (orbit (heatFlow μ hμ) x r)) := by
    rw [lap,← (proj n).integral_comp_comm (((action hμ).curve x).good s hs),lap]
    simp only [weighted,map_smul]
  rw [hm]
  have h : lap s (fun r => proj n (orbit (heatFlow μ hμ) x r)) =
      lap (s+μ n) (fun _ => x n) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change exp (-s*r) * heatFlow μ hμ r x n = exp (-(s+μ n)*r) * x n
    rw [component_nonneg hμ _ (le_of_lt hr),← mul_assoc,← exp_add]
    congr 2
    ring
  rw [h,lap_const (add_pos_of_pos_of_nonneg hs (hμ n)),smul_eq_mul]

theorem generator (hμ : ∀ n, 0 ≤ μ n) (x y : V) :
    graph (heatFlow μ hμ) x y ↔ ∀ n, y n = -μ n * x n := by
  rw [(action hμ).identity]
  constructor
  · intro h n
    have he := congrArg (proj n) (h 1 zero_lt_one)
    rw [map_sub,map_smul,diagonal_lap hμ y n zero_lt_one,
      diagonal_lap hμ x n zero_lt_one,one_smul] at he
    change 1 / (1+μ n) * y n = 1 / (1+μ n) * x n - x n at he
    have hp := add_pos_of_pos_of_nonneg zero_lt_one (hμ n)
    field_simp at he
    linarith
  intro h s hs
  apply lp.ext
  funext n
  change proj n _ = proj n (s • lap s (orbit (heatFlow μ hμ) x) - x)
  rw [map_sub,map_smul,diagonal_lap hμ y n hs,
    diagonal_lap hμ x n hs,smul_eq_mul,h n]
  change _ = s * (1/(s+μ n)*x n) - x n
  have hp := add_pos_of_pos_of_nonneg hs (hμ n)
  field_simp
  ring

#print axioms generator

end Modes

end NonLocalLib.Application.H4.Fifth
