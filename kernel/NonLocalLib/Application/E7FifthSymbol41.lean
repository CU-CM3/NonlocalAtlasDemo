module

public import NonLocalLib.Application.E7FifthWave41
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · The calibrated symbol in the reverse direction

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 4–6 and 11–12.
From finite fractional energy in frequency space, first integrate
the nonnegative kernel–packet product along the increment variable.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Dissipation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {R ρ H₀ m ℓ θ F : ℝ} {f g W φ : E → ℝ}

open E6Continue.Spectral E6Conservation FourierTransform SchwartzMap
variable {v : Waves E} {σ : ℝ}

def term (σ : ℝ) (v : Waves E) (p : E × E) :=
  coefficient E σ * (radial (exponent E σ) p.1 * phase p.1 p.2) * spectrum v p.2

theorem term_nn (hσ : σ ∈ Ioo (0:ℝ) 2) (v : Waves E) (p : E × E) : 0 ≤ term σ v p :=
  mul_nonneg (mul_nonneg (coefficient_pos hσ).le (mul_nonneg (rad_nn _ _)
    (sq_nonneg _))) (sq_nonneg _)

theorem term_meas (σ : ℝ) (v : Waves E) : Measurable (term σ v) := by
  have hm : Measurable (spectrum v) :=
    (Lp.stronglyMeasurable (𝓕 v : Waves E)).measurable.norm.pow_const _
  exact (measurable_const.mul ((measurable_fst.norm.pow_const _).mul
    phase_cont.measurable)).mul (hm.comp measurable_snd)

theorem vertical (hσ : σ ∈ Ioo (0:ℝ) 2) (v : Waves E) (ξ : E) :
    (∫ z, term σ v (z,ξ)) = fractional σ v ξ := by
  simp only [term,integral_mul_const,integral_const_mul]
  rw [fractional,← calibrated hσ ξ]
  rfl

theorem vertical_int (hσ : σ ∈ Ioo (0:ℝ) 2) (v : Waves E) (ξ : E) (hξ : ξ ≠ 0) :
    Integrable (fun z => term σ v (z,ξ)) := by
  have hi : Integrable (fun z => radial (exponent E σ) z * phase z ξ) := by
    by_contra hn
    have h := calibrated hσ ξ
    rw [symbol,integral_undef hn,mul_zero] at h
    exact (Real.rpow_pos_of_pos (mul_pos (by positivity : (0:ℝ) < 2*π)
      (norm_pos_iff.mpr hξ)) σ).ne h
  exact (hi.const_mul (coefficient E σ)).mul_const (spectrum v ξ)

theorem spectral_int (hσ : σ ∈ Ioo (0:ℝ) 2) (hi : Integrable (fractional σ v)) :
    Integrable (term σ v) (pairs E) := by
  refine (integrable_prod_iff' (term_meas _ _).aestronglyMeasurable).mpr ⟨?_,?_⟩
  · have ha : ∀ᵐ ξ : E, ξ ≠ 0 := by simp [ae_iff]
    exact ha.mono (fun ξ h => vertical_int hσ _ ξ h)
  simp_rw [Real.norm_of_nonneg (term_nn hσ _ _),vertical hσ]
  exact hi

theorem horizontal (hv : ⇑v =ᵐ[volume] complexify u) (σ : ℝ) (z : E) :
    (∫ ξ, term σ v (z,ξ)) =
      coefficient E σ * radial (exponent E σ) z * (∫ x, (u (x+z) - u x)^2) := by
  rw [← (gap hv z).2,← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ξ
  unfold term
  ring

end Dissipation

end NonLocalLib.Application.E7Fifth
