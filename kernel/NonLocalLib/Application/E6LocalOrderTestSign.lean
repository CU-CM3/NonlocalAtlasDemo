module

public import NonLocalLib.Application.E6LocalOrderSmoothLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonicity for the regularized equation, derived without differentiating the solution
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

variable [Nontrivial E]

theorem test_nonpositive {G : ℝ → ℝ} (hg : Monotone G) (hc : Continuous G)
    (hh : 0 ≤ h) (hd : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (hm : Measurable u) (hB : 0 ≤ B) (hb : ∀ᵐ y, |u y| ≤ B)
    (hi : Integrable (G ∘ blend η u))
    (he : ∀ x : E, h * localTest u (reflectTest η x) = -blend η v x) :
    (∫ x, blend η v x * G (blend η u x)) ≤ 0 := by
  obtain ⟨K,hK⟩ := smooth_uniform hd hk hm hB hb
  let F := fun (n : ℕ) (x : E) => h * op (orders n) (blend η u) x * G (blend η u x)
  have ht : Tendsto (fun n => ∫ x, F n x) atTop
      (𝓝 (∫ x, -(blend η v x * G (blend η u x)))) := by
    have hu := blend_meas hd.continuous.measurable hm
    refine tendsto_integral_of_dominated_convergence (fun x => (h*K)*|G (blend η u x)|)
      (fun n => ((measurable_const.mul (op_meas (orders n) hu)).mul
        (hc.measurable.comp hu)).aestronglyMeasurable) (hi.abs.const_mul _) ?_ ?_
    · intro n
      filter_upwards with x
      simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK n x) hh) (abs_nonneg _)
    filter_upwards with x
    rw [← neg_mul,← he x]
    exact ((smooth_limit hd hk hm hb x).const_mul h).mul_const _
  rw [integral_neg] at ht
  apply neg_nonneg.mp
  apply ge_of_tendsto ht
  filter_upwards with n
  simp only [F,mul_assoc,integral_const_mul]
  exact mul_nonneg hh (monotone_pair hg hc (orders_in n) hd hk hm hb hi)

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
