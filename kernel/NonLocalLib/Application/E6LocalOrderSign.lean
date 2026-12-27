module

public import NonLocalLib.Application.E6LocalOrderSlice
public import NonLocalLib.Application.E6LocalOrderMonotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonnegative pairing with an integrable monotone function of the smoothed field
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

theorem pair_int (hs : σ ∈ Ioo (0:ℝ) 2) (hd : ContDiff ℝ ∞ η)
    (hk : HasCompactSupport η) (hm : Measurable u) (hb : ∀ᵐ y, |u y| ≤ B)
    (hv : Measurable v) (hi : Integrable v) :
    Integrable (fun z : E × E => probe σ (blend η u) z * v z.2) (volume.prod volume) := by
  have hd' := blend_meas hd.continuous.measurable hm
  have hp : Measurable (fun z : E × E => probe σ (blend η u) z * v z.2) := by
    unfold probe second radial
    fun_prop
  rw [integrable_prod_iff' hp.aestronglyMeasurable]
  have he := slice_bound hs hd hk hm hb
  refine ⟨Eventually.of_forall (fun x => (he x).1.mul_const (v x)),?_⟩
  apply (hi.norm.const_mul ((∫ z, ‖probe σ η z‖ ∂volume.prod volume) * B)).mono'
    hp.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp only [norm_mul, integral_mul_const]
  exact mul_le_mul_of_nonneg_right (he x).2 (norm_nonneg _)

theorem monotone_pair {G : ℝ → ℝ} (hg : Monotone G) (hc : Continuous G)
    (hs : σ ∈ Ioo (0:ℝ) 2) (hd : ContDiff ℝ ∞ η)
    (hk : HasCompactSupport η) (hm : Measurable u) (hb : ∀ᵐ y, |u y| ≤ B)
    (hi : Integrable (G ∘ blend η u)) :
    0 ≤ ∫ x, op σ (blend η u) x * G (blend η u x) := by
  have h := blend_meas hd.continuous.measurable hm
  have ht := pair_int hs hd hk hm hb (hc.measurable.comp h) hi
  have h₁ := blend_bound (hd.continuous.integrable_of_hasCompactSupport hk) hb
  have he : (∫ x, op σ (blend η u) x * G (blend η u x)) =
      coefficient E σ * ∫ z, probe σ (blend η u) z * (G ∘ blend η u) z.2 ∂volume.prod volume := by
    rw [integral_prod_symm _ ht,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [integral_mul_const,op,mul_assoc]
    rfl
  rw [he,integral_prod _ ht]
  refine mul_nonneg (coefficient_pos hs).le (integral_nonneg (fun z => ?_))
  simp only [probe,Function.comp_apply,mul_assoc,integral_const_mul]
  exact mul_nonneg (rad_nn _ _) (second_nonnegative hg h h₁ hi z)

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
