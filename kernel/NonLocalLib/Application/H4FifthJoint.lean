module

public import NonLocalLib.Application.H4FifthSeriesContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Joint continuity for contractions on the coefficient space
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
variable {D : Type*} [TopologicalSpace D] {x : D → V} {μ : ℕ → ℝ}
    {f : ℕ → D → ℝ} {u : D → ℝ}

theorem joint {F : ℝ → V → V} (ht : ∀ x, Continuous (fun t => F t x))
    {M : ℝ} (hx : ∀ t x y, dist (F t x) (F t y) ≤ M * dist x y) :
    Continuous (fun p : ℝ × V => F p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have h : Continuous (fun q : ℝ × V => M * dist q.2 p.2 + dist (F q.1 p.2) (F p.1 p.2)) :=
    (continuous_const.mul (continuous_snd.dist continuous_const)).add
      (((ht _).comp continuous_fst).dist continuous_const)
  have hh : Tendsto (fun q : ℝ × V => M * dist q.2 p.2 + dist (F q.1 p.2) (F p.1 p.2))
      (𝓝 p) (𝓝 0) := by
    simpa only [ContinuousAt,dist_self,mul_zero,zero_add] using h.continuousAt (x:=p)
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) hh
  exact (dist_triangle _ (F q.1 p.2) _).trans (add_le_add (hx q.1 q.2 p.2) le_rfl)

theorem joint_multiplier {m : ℝ → ℕ → ℝ} (hm : ∀ t n, |m t n| ≤ 1)
    (hc : ∀ n, Continuous (fun t => m t n)) :
    Continuous (fun p : ℝ × V => multiply (m p.1) (hm p.1) p.2) := by
  apply joint (F:=fun t => multiply (m t) (hm t)) (M:=1)
  · intro x
    apply of_abs_sum
    · intro n
      exact (hc n).mul continuous_const
    have he : (fun t => ‖multiply (m t) (hm t) x‖) = fun t => ∑' n, |m t n * x n| :=
      funext fun t => (series (multiply (m t) (hm t) x)).tsum_eq.symm
    rw [he]
    refine continuous_tsum (f:=fun n t => |m t n * x n|)
      (fun n => ((hc n).mul continuous_const).abs) (series x).summable ?_
    intro n t
    rw [Real.norm_eq_abs,abs_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hm t n)
  intro t x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact ((multiply _ (hm t)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (multiply_bound _ (hm t)) (norm_nonneg _))

#print axioms joint_multiplier

end Modes

end NonLocalLib.Application.H4.Fifth
