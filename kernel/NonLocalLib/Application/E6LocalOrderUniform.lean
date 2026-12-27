module

public import NonLocalLib.Application.E6LocalOrderProbe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform pointwise bound via an integrable Fourier multiplier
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

theorem op_bdd (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ ∈ Ioo (0:ℝ) 2, ∀ x, |op σ φ x| ≤ K := by
  let f := (complex_compact hk).toSchwartzMap (complex_smooth hd)
  let g : SchwartzMap E ℂ := 𝓕 f
  have hb : Integrable (fun ξ => ‖g ξ‖ + ‖2 * π‖^2 * (‖ξ‖^2 * ‖g ξ‖)) :=
    g.integrable.norm.add ((SchwartzMap.integrable_pow_mul volume g 2).const_mul _)
  refine ⟨∫ ξ, ‖g ξ‖ + ‖2 * π‖^2 * (‖ξ‖^2 * ‖g ξ‖), integral_nonneg (fun _ => by positivity), ?_⟩
  intro σ hσ x
  let s := σ / 2
  have hs : s ∈ Ioo (0:ℝ) 1 := ⟨half_pos hσ.1,by unfold s; linarith [hσ.2]⟩
  rw [← Real.norm_eq_abs,← Complex.norm_real,complex_op hσ]
  change ‖Fractional.laplace s _ f x‖ ≤ _
  rw [← Fractional.inverse_multiplier hs.1 hs.2 (unit_norm E) f,Real.fourierInv_eq']
  apply norm_integral_le_of_norm_le hb
  filter_upwards with ξ
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I,one_mul,norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have h : ‖(2 * π) • ξ‖ ^ (2*s) ≤ 1 + ‖(2 * π) • ξ‖ ^ 2 := by
    rcases le_total ‖(2 * π) • ξ‖ 1 with hh|hh
    · exact (Real.rpow_le_one (norm_nonneg _) hh (by linarith [hs.1] : 0 ≤ 2*s)).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    · rw [← Real.rpow_two]
      exact (Real.rpow_le_rpow_of_exponent_le hh (by linarith [hs.2] : 2*s ≤ 2)).trans
        (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg (g ξ))).trans_eq (by rw [norm_smul]; ring)

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
