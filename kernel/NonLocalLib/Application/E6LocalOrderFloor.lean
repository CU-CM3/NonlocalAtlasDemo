module

public import NonLocalLib.Application.E6LocalOrderScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of the normalization uniformly up to order two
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

variable [Nontrivial E]

theorem coefficient_bound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ ∈ Ico (1:ℝ) 2, coefficient E σ ≤ K := by
  let e := unitVector E
  have he : ‖e‖ = 1 := unit_norm E
  let x := (1/2:ℝ) • e
  have hx : 0 < ‖x‖ := by simp [x,norm_smul,he]
  have hp : 0 < phase x e := by
    rw [phase,Real.fourierChar_apply,show 2 * π * ⟪x,e⟫ = π by
      rw [show x = (1/2:ℝ) • e by rfl,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
      ring,Complex.exp_pi_mul_I]
    exact pow_pos (norm_pos_iff.mpr (by norm_num)) _
  let F := fun (s : ℝ) (z : E) => radial (exponent E s) z * phase z e
  have hct (s : ℝ) : ContinuousAt (F s) x :=
    (continuous_norm.continuousAt.rpow_const (Or.inl hx.ne')).mul
      (phase_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  have h0 (s : ℝ) (z : E) : 0 ≤ F s z := mul_nonneg (rad_nn _ _) (sq_nonneg _)
  let G := fun z => min (F 1 z) (F 2 z)
  have hg : 0 ≤ G := fun z => le_min (h0 _ z) (h0 _ z)
  have hi : Integrable G := by
    refine (symbol_int (by constructor <;> norm_num : (1:ℝ) ∈ Ioo 0 2) he).mono' ?_ ?_
    · have hc : Continuous (fun z : E => phase z e) :=
        phase_cont.comp (continuous_id.prodMk continuous_const)
      have hf (s : ℝ) : Measurable (F s) :=
        (measurable_norm.pow_const _).mul hc.measurable
      exact ((hf 1).min (hf 2)).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hg z)]; exact min_le_left _ _
  have hG : 0 < ∫ z, G z := by
    apply (integral_pos_iff_support_of_nonneg hg hi).mpr
    have hn (s : ℝ) : 0 < F s x := mul_pos (Real.rpow_pos_of_pos hx _) hp
    exact Measure.measure_pos_of_mem_nhds volume
      (((hct 1).min (hct 2)).eventually_ne (lt_min (hn 1) (hn 2)).ne')
  refine ⟨(1 + 2 * π) ^ (2:ℝ) / (∫ z, G z), by positivity, ?_⟩
  intro σ h
  have hs : σ ∈ Ioo (0:ℝ) 2 := ⟨lt_of_lt_of_le zero_lt_one h.1,h.2⟩
  have hf : (2 * π) ^ σ ≤ (1 + 2 * π) ^ (2:ℝ) :=
    (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one) hs.1.le).trans
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) h.2.le)
  refine div_le_div₀ (by positivity) hf hG ?_
  apply integral_mono hi (symbol_int hs he)
  intro z
  rcases le_total ‖z‖ 1 with hz|hz
  · apply (min_le_left _ _).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    by_cases hv : z = 0
    · simp only [radial,exponent,hv,norm_zero,le_refl,Real.zero_rpow (by
        linarith [hs.1,Nat.cast_nonneg (α := ℝ) (finrank ℝ E)] :
        -((finrank ℝ E:ℝ)+σ) ≠ 0),Real.zero_rpow (by
        linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)] : -((finrank ℝ E:ℝ)+1) ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hv) hz
      (neg_le_neg (add_le_add le_rfl h.1))
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hz (neg_le_neg (add_le_add le_rfl h.2.le)))
      (sq_nonneg _))

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
