module

public import NonLocalLib.Application.H4FifthData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The time derivative as a jointly continuous family of operators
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

def mean (P : Measure Ω) (U : Ω → ℝ → ℝ) := ∫ ω, inverse (U ω) 1 ∂P

omit [IsProbabilityMeasure P] in
theorem mean_nonneg (H : Stable P U β) : 0 ≤ mean P U :=
  integral_nonneg fun ω => (H.clock.paths ω).inverse_nonneg _

theorem contraction (hμ : ∀ n, 0 ≤ μ n) (x : V) (s : ℝ) :
    ‖orbit (heatFlow μ hμ) x s‖ ≤ ‖x‖ :=
  ((heatFlow μ hμ s).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (multiply_bound _ (multiplier_bound hμ s)))

theorem tilt_int (H : Stable P U β) (hμ : ∀ n, 0 ≤ μ n) (x : V) (q : ℝ) :
    Integrable (fun ω => inverse (U ω) 1 • heatFlow μ hμ (q*inverse (U ω) 1) x) P :=
  (H.finite_mean.mul_const ‖x‖).mono'
    ((H.meas 1).aestronglyMeasurable.smul (H.mul_meas ((action hμ).strong x) q))
    (Eventually.of_forall (H.tilt_bound (contraction hμ x) q))

theorem tilt_norm (H : Stable P U β) (hμ : ∀ n, 0 ≤ μ n) (x : V) (q : ℝ) :
    ‖tilt P U (orbit (heatFlow μ hμ) x) q‖ ≤ mean P U * ‖x‖ := by
  rw [mean,← integral_mul_const]
  exact norm_integral_le_of_norm_le (H.finite_mean.mul_const ‖x‖)
    (Eventually.of_forall (H.tilt_bound (contraction hμ x) q))

theorem tilt_joint (H : Stable P U β) (hμ : ∀ n, 0 ≤ μ n) :
    Continuous (fun p : ℝ × V => tilt P U (orbit (heatFlow μ hμ) p.2) p.1) := by
  refine joint (F:=fun q x => tilt P U (orbit (heatFlow μ hμ) x) q)
    (fun x => (H.tilt_curve ((action hμ).curve x)).cont) (M:=mean P U) ?_
  intro q x y
  have h := tilt_norm H hμ (x-y) q
  simp only [tilt,orbit,map_sub,smul_sub,integral_sub (tilt_int H hμ x q)
    (tilt_int H hμ y q)] at h
  rw [dist_eq_norm,dist_eq_norm]
  exact h

#print axioms tilt_joint

end Modes

end NonLocalLib.Application.H4.Fifth
