module

public import NonLocalLib.Application.A7UniformDecay
public import NonLocalLib.Application.A7FifthClock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Uniform extinction without a lower power law

The integrable Fourier datum dominates all profiles. In positive
dimension the zero mode is a null set for the frequency integral.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Kernel.Convolution
open Real Module
open scoped FourierTransform ComplexConjugate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

variable [Nontrivial X]

theorem extinction (h : Law J) {u : State X} (hi : Integrable (wave u)) :
    Tendsto (height J u) atTop (𝓝 0) := by
  let F := profile (loss J) (wave u)
  have hl : Tendsto (fun t => ∫ ξ, ‖F t ξ‖) atTop (𝓝 0) := by
    rw [← integral_zero (μ:=volume) X ℝ]
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖wave u ξ‖)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact (profile_integrable h.continuous.measurable h.loss_nonneg hi ht).norm.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      filter_upwards with ξ
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      unfold F
      rw [profile,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (h.loss_nonneg ξ) ht)))
    · exact hi.norm
    · have hz : ∀ᵐ ξ : X ∂volume, ξ ≠ 0 := by simp [ae_iff]
      filter_upwards [hz] with ξ hξ
      have ht : Tendsto (fun t : ℝ => -(loss J ξ * t)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (h.strict hξ))
      have he := ((Real.tendsto_exp_atBot.comp ht).mul_const ‖wave u ξ‖)
      rw [zero_mul] at he
      exact he.congr (fun t => by
        simp only [F,profile,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        rfl)
  have hb (t : ℝ) (x : X) : ‖density (loss J) (wave u) t x‖ ≤ ∫ ξ, ‖F t ξ‖ := by
    rw [density,Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  apply squeeze_zero _ (fun t => ciSup_le (hb t)) hl
  intro t
  have hbd : BddAbove (range fun x => ‖density (loss J) (wave u) t x‖) :=
    ⟨_,by rintro _ ⟨x,rfl⟩; exact hb t x⟩
  exact (norm_nonneg _).trans (le_ciSup hbd (0:X))

theorem log_nonnegative (h : Law J) {c : ℝ} (g : logExpansion J c) : 0 ≤ c := by
  apply ge_of_tendsto g
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0:X) zero_lt_one)] with x hx hx'
  rw [mem_ball,dist_zero_right] at hx'
  have hl : 0 ≤ 1 - (angular J x).re := h.loss_nonneg ((2 * π)⁻¹ • x)
  exact div_nonneg hl (mul_nonneg (sq_nonneg _)
    (neg_nonneg.mpr (Real.log_neg (norm_pos_iff.mpr hx) hx').le))

end NonLocalLib.Application.A7.Fifth
