module

public import NonLocalLib.Application.E6BayVelocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling L¹ travel by quadratic energy on a finite base
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Mild E6StepMoment E6EulerGrid E6EulerContinuity
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] Base ν} {J : Resolver ν} {Z : ℝ → bounded ν → H}
    {U : ℝ≥0 → bounded ν → bounded ν} {m h c B : ℝ} {hm : 0 < m}
    {P G : H} {f u v : bounded ν} {s : ℝ≥0}

variable {R : Flow (bounded ν)} {w : ℝ → Lp ℝ 1 ν} {a t r : ℝ}

theorem linear_step {D : ℝ → ℝ} (hc : Control ν a (fun t => zed 1 (w t)) D)
    (ht : a ≤ t) (hh : 0 < h) :
    2 * dist (w (t+h)) (w t) ≤ D t - D (t+h) + h * ν.real univ := by
  have hl := hc.step t ht (t+h) (lt_add_of_pos_right _ hh)
  have he : midpoint 1 = 1 := by unfold E6Continue.midpoint; norm_num
  simp only [zed,he,E6Mild.identity,add_sub_cancel_left] at hl
  let d := fun x => w (t+h) x - w t x
  have hi : Integrable (fun x => d x ^ 2) ν := by
    have hs := hc.difference ht (ht.trans (le_add_of_nonneg_right hh.le))
    simp only [zed,he,E6Mild.identity] at hs
    exact (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs
  have hk : Integrable (fun x => |d x|) ν :=
    ((L1.integrable_coeFn (w (t+h))).sub (L1.integrable_coeFn (w t))).abs
  have he' : (∫ x, 2*h*|d x| ∂ν) ≤ ∫ x, d x ^ 2 + h^2 ∂ν := by
    apply integral_mono (hk.const_mul _) (hi.add (integrable_const _))
    intro x
    change 2*h*|d x| ≤ d x ^ 2 + h^2
    nlinarith only [sq_nonneg (|d x|-h),sq_abs (d x)]
  rw [integral_const_mul,integral_add hi (integrable_const _),integral_const,smul_eq_mul] at he'
  change (∫ x, d x^2 ∂ν) ≤ h * (D t - D (t+h)) at hl
  rw [E6EulerComparison.dist_eq,OrderGap.distance]
  change 2 * (∫ x, |d x| ∂ν) ≤ _
  apply le_of_mul_le_mul_left _ hh
  linarith only [he',hl]

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
