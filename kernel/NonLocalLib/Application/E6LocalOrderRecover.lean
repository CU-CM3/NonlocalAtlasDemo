module

public import NonLocalLib.Application.E6LocalOrderMollifier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovery at almost every Lebesgue point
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

variable {η : E → ℝ} {β : ContDiffBump (0:E)}

theorem blend_ae (hu : LocallyIntegrable u volume) :
    ∀ᵐ x, Tendsto (fun n => blend (kernelAt E n) u x) atTop (𝓝 (u x)) := by
  have hr : Tendsto (fun n => (bump E n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hh : ∀ᶠ n in atTop, (bump E n).rOut ≤ 2 * (bump E n).rIn := by
    filter_upwards with n
    simp only [bump]
    linarith
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr hh hu]
    with x hx
  apply hx.congr'
  filter_upwards with n
  rw [MeasureTheory.convolution_eq_swap]
  rfl

theorem loc_int (hu : Measurable u) (hb : ∀ᵐ x, |u x| ≤ B) :
    LocallyIntegrable u volume := by
  intro x
  refine ⟨closedBall x 1,closedBall_mem_nhds x zero_lt_one,?_⟩
  exact (integrableOn_const (C := B) (isCompact_closedBall x 1).measure_lt_top.ne).mono'
    hu.aestronglyMeasurable.restrict (ae_restrict_of_ae hb)

theorem blend_abs (n : ℕ) (x : E) :
    |blend (kernelAt E n) u x| ≤ blend (kernelAt E n) (fun y => |u y|) x := by
  rw [← Real.norm_eq_abs,blend]
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ reflectTest (kernelAt E n) x y from
    (bump E n).nonneg_normed _)]

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
