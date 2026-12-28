module

public import NonLocalLib.Application.A7FifthMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Scaled comparison for every spatial point

Fourier inversion makes the L¹ error an upper bound uniform in the
spatial point. The common bound tends to zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Real Topology Module NonLocalLib.Kernel.Convolution
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
variable {a A b r t : ℝ} {x ξ : X}

variable [Nontrivial X]

theorem scaled_distance (ha : 0 < a) (hA : 0 < A) (u : State X) (ht : 0 < t)
    (x : X) :
    ‖t ^ ((finrank ℝ X:ℝ)/a) • density (heat a A) (wave u) t (zoom a t • x) -
      wave u 0 * 𝓕⁻ (multiplier (X:=X) a A) x‖ ≤ ∫ ξ, signedError a A u t ξ := by
  rw [zoom_heat ha A u ht,Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg,
    Real.fourier_eq,Real.fourier_eq,← integral_const_mul,← integral_sub
      ((Real.fourierIntegral_convergent_iff (-x)).mpr (scaledHeat_integrable ha hA u t))
      (((Real.fourierIntegral_convergent_iff (-x)).mpr
        (integrable_multiplier ha hA)).const_mul (wave u 0))]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards with ξ
  rw [mul_smul_comm,← smul_sub,Circle.norm_smul]
  rfl

def errorBudget (J : X → ℝ) (a A : ℝ) (u : State X) (t : ℝ) :=
  t ^ ((finrank ℝ X:ℝ)/a) * gapIntegral J a A (wave u) t + ∫ ξ, signedError a A u t ξ

theorem budgets (h : Law J) (ha : 0 < a) (hA : 0 < A) (g : Expansion J a A)
    {u : State X} (hu : Integrable (wave u)) :
    Tendsto (errorBudget J a A u) atTop (𝓝 0) := by
  have ht := (decay h ha hA g hu (wave_bound u)).add (signed_tendsto ha hA u)
  rwa [add_zero] at ht

theorem deviation (h : Law J) (ha : 0 < a) (hA : 0 < A) {u : State X}
    (hu : Integrable (wave u)) (ht : 0 < t) (x : X) :
    ‖t ^ ((finrank ℝ X:ℝ)/a) • density (loss J) (wave u) t (zoom a t • x) -
        wave u 0 * 𝓕⁻ (multiplier (X:=X) a A) x‖ ≤ errorBudget J a A u t := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add _ (scaled_distance ha hA u ht x))
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  exact mul_le_mul_of_nonneg_left (diff_point h a hA hu ht.le _) (Real.rpow_nonneg ht.le _)

#print axioms deviation

end NonLocalLib.Application.A7.Fifth
