module

public import NonLocalLib.Application.E6LocalOrderStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oscillation averaged over displacements
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable {R : ℕ → ℝ}
def oscill (u : E → ℝ) (r : ℝ) (x : E) :=
  (∫ z in closedBall (0:E) (2*r), |u (x-z)-u x|) / volume.real (closedBall (0:E) r)

theorem oscill_pos (u : E → ℝ) (r : ℝ) (x : E) : 0 ≤ oscill u r x :=
  div_nonneg (integral_nonneg fun _ => abs_nonneg _) measureReal_nonneg

theorem oscill_sum (hm : Measurable u) (hu : Integrable u) (hr : 0 < r)
    (h : ∀ z : E, ‖z‖ ≤ 2*r → OrderGap.distance volume (move z u) u ≤ ε) :
    Integrable (oscill u r) ∧
      (∫ x, oscill u r x) ≤ ε * 2 ^ finrank ℝ E := by
  let D := closedBall (0:E) (2*r)
  let ν := (volume : Measure E).restrict D
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let F := fun w : E × E => |u (w.1-w.2)-u w.1|
  have mf : Measurable F := by unfold F; fun_prop
  have k (z : E) : Integrable (fun x => F (x,z)) := ((move_int hu z).sub hu).abs
  have b : ∀ᵐ z ∂ν, (∫ x, F (x,z)) ≤ ε := by
    filter_upwards [ae_restrict_mem (s:=D) measurableSet_closedBall] with z hz
    rw [show D = closedBall (0:E) (2*r) from rfl,mem_closedBall,dist_zero_right] at hz
    exact h _ hz
  have hi : Integrable F (volume.prod ν) := by
    apply (integrable_prod_iff' mf.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall k,(integrable_const ε).mono'
      (mf.stronglyMeasurable.norm.integral_prod_left.aestronglyMeasurable) ?_⟩
    filter_upwards [b] with z hz
    simp only [F,Real.norm_eq_abs,abs_abs] at *
    rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact hz
  refine ⟨hi.integral_prod_left.div_const (volume.real (closedBall (0:E) r)),?_⟩
  change (∫ x, (∫ z, F (x,z) ∂ν) / volume.real (closedBall (0:E) r)) ≤ _
  rw [integral_div,integral_integral_swap hi,div_le_iff₀ (vol_pos _ hr)]
  apply (integral_mono_ae hi.integral_prod_right (integrable_const ε) b).trans_eq
  change (∫ _ in closedBall (0:E) (2*r), ε) = _
  rw [setIntegral_const,smul_eq_mul,Measure.addHaar_real_closedBall _ _ hr.le,
    Measure.addHaar_real_closedBall _ _ (by positivity : 0 ≤ 2*r),mul_pow]
  ring

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
