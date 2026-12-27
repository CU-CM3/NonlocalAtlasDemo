module

public import NonLocalLib.Application.E6ChamberCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A smooth positive floor with slope between zero and one
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω

def tilt (δ x : ℝ) := Real.smoothTransition (-x/δ)
def debt (δ x : ℝ) := ∫ y in (0:ℝ)..x, tilt δ y

theorem tilt_smooth (δ : ℝ) : ContDiff ℝ ∞ (tilt δ) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.neg.div_const δ)

theorem debt_deriv (δ x : ℝ) : HasDerivAt (debt δ) (tilt δ x) x := by
  have ht := (tilt_smooth δ).continuous
  exact intervalIntegral.integral_hasDerivAt_right (ht.intervalIntegrable 0 x)
    ht.stronglyMeasurable.stronglyMeasurableAtFilter ht.continuousAt

theorem debt_smooth (δ : ℝ) : ContDiff ℝ ∞ (debt δ) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (debt_deriv δ x).differentiableAt,?_⟩
  rw [show deriv (debt δ) = tilt δ from funext fun x => (debt_deriv δ x).deriv]
  exact tilt_smooth δ

theorem debt_lipschitz (δ : ℝ) : LipschitzWith 1 (debt δ) := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun x => (debt_deriv δ x).differentiableAt)
  intro x
  rw [(debt_deriv δ x).deriv]
  change ‖tilt δ x‖ ≤ (1:ℝ)
  unfold tilt
  rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem debt_zero (hδ : 0 < δ) {x : ℝ} (hx : 0 ≤ x) : debt δ x = 0 := by
  rw [debt,intervalIntegral.integral_of_le hx]
  apply setIntegral_eq_zero_of_forall_eq_zero
  exact fun _ hy => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy.1.le) hδ.le)

theorem floor_nonneg (hδ : 0 < δ) (x : ℝ) : 0 ≤ x - debt δ x + δ := by
  by_cases hx : 0 ≤ x
  · rw [debt_zero hδ hx,sub_zero]
    exact add_nonneg hx hδ.le
  have ht := (tilt_smooth δ).continuous
  have hh {y : ℝ} (hy : y ≤ 0) : debt δ y ≤ 0 := by
    rw [debt,intervalIntegral.integral_symm,intervalIntegral.integral_of_le hy]
    exact neg_nonpos.mpr (integral_nonneg fun _ => Real.smoothTransition.nonneg _)
  by_cases h : -δ ≤ x
  · linarith only [h,hh (le_of_not_ge hx)]
  have he := intervalIntegral.integral_add_adjacent_intervals (ht.intervalIntegrable (μ := volume) x (-δ))
    (ht.intervalIntegrable (-δ) 0)
  have hi : (∫ y in x..-δ, tilt δ y) = -δ - x := by
    calc
      _ = ∫ _ in x..-δ, (1:ℝ) := by
        rw [intervalIntegral.integral_of_le (le_of_not_ge h),
          intervalIntegral.integral_of_le (le_of_not_ge h)]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro y hy
        exact Real.smoothTransition.one_of_one_le
          ((one_le_div hδ).mpr (by linarith only [hy.2]))
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
  have hd := hh (neg_nonpos.mpr hδ.le)
  rw [debt,intervalIntegral.integral_symm] at hd ⊢
  linarith only [he,hi,hd]

end NonLocalLib.Application.E6Cylinder.Trajectories
