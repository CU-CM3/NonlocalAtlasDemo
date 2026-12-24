module

public import NonLocalLib.Application.F7
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Fractional Real FourierTransform Laplacian
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F7

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Interpolate the Fourier multiplier, excluding only the null frequency
when passing to order zero. -/
theorem multiplierLimit (f : SchwartzMap E ℂ) (x : E) {l : Filter ℝ}
    [l.IsCountablyGenerated] {t : ℝ} (hl : Tendsto id l (𝓝 t))
    (hi : Ioo (0:ℝ) 1 ∈ l) :
    Tendsto (fun s => 𝓕⁻ (fun ξ => (‖(2 * π) • ξ‖ ^ (2*s) : ℝ) • f ξ) x) l
      (𝓝 (𝓕⁻ (fun ξ => (‖(2 * π) • ξ‖ ^ (2*t) : ℝ) • f ξ) x)) := by
  simp_rw [Real.fourierInv_eq']
  have hb : Integrable (fun ξ => ‖f ξ‖ + ‖2 * π‖^2 * (‖ξ‖^2 * ‖f ξ‖)) :=
    f.integrable.norm.add ((SchwartzMap.integrable_pow_mul volume f 2).const_mul _)
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hb
  · have h : ∀ᵐ ξ : E, ξ ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [h] with ξ hξ
    have hn : ‖(2 * π) • ξ‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (smul_ne_zero (by positivity : 2 * π ≠ 0) hξ)
    exact tendsto_const_nhds.smul
      ((tendsto_const_nhds.rpow (tendsto_const_nhds.mul hl) (Or.inl hn)).smul
        tendsto_const_nhds)
  · filter_upwards [hi] with s hs
    have hs' : 0 ≤ 2*s := by linarith [hs.1]
    apply Continuous.aestronglyMeasurable
    have hf := f.continuous
    fun_prop
  · filter_upwards [hi] with s hs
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
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg (f ξ))).trans_eq (by rw [norm_smul]; ring)

omit [Nontrivial E] in
theorem multiplierOne (f : SchwartzMap E ℂ) (x : E) :
    𝓕⁻ (fun ξ => (‖(2 * π) • ξ‖ ^ (2*(1:ℝ)) : ℝ) • 𝓕 f ξ) x =
      -(Δ (f : E → ℂ)) x := by
  have hg : (fun ξ : E => ‖ξ‖ ^ 2).HasTemperateGrowth := by fun_prop
  rw [← SchwartzMap.laplacian_apply, SchwartzMap.laplacian_eq_fourierMultiplierCLM,
    SchwartzMap.fourierMultiplierCLM_apply, smul_apply, neg_smul, neg_neg,
    SchwartzMap.fourierInv_coe, SchwartzMap.smulLeftCLM_apply hg]
  simp_rw [mul_one, Real.rpow_two, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),
    mul_pow (2 * π), mul_smul ((2 * π)^2)]
  rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_smul]
  apply integral_congr_ae
  filter_upwards with ξ
  exact smul_comm _ _ _

-- claim: F7-result-3@1
/-- Proposition 4.4, p. 30. Both pointwise limits for smooth compactly supported
functions, allowing complex values and any nontrivial finite-dimensional
real inner product space. The first clause also identifies the centered
integral with the normalized principal value for all intermediate orders.
The proof uses dominated convergence after Fourier inversion and the
classical Laplacian multiplier at the upper endpoint. -/
theorem fractionalEndpointLimits {e : E} (he : ‖e‖ = 1) {u : E → ℂ}
    (hu : HasCompactSupport u) (hu' : ContDiff ℝ ∞ u) (x : E) :
    (∀ s : ℝ, 0 < s → s < 1 →
      Tendsto (truncatedIntegral s e u x) (𝓝[>] 0) (𝓝 (laplace s e u x))) ∧
    Tendsto (fun s => laplace s e u x) (𝓝[>] 0) (𝓝 (u x)) ∧
    Tendsto (fun s => laplace s e u x) (𝓝[<] 1) (𝓝 (-(Δ u) x)) := by
  let f := hu.toSchwartzMap hu'
  have hf : (f : E → ℂ) = u := rfl
  rw [← hf]
  refine ⟨fun _ hs hs' => principal_value hs hs' e f x, ?_, ?_⟩
  · have hh := multiplierLimit (𝓕 f) x (tendsto_id.mono_left nhdsWithin_le_nhds)
      (Ioo_mem_nhdsGT zero_lt_one)
    have hc : 𝓕⁻ (fun ξ => (‖(2 * π) • ξ‖ ^ (2*(0:ℝ)) : ℝ) • 𝓕 f ξ) x = f x := by
      simp only [mul_zero,Real.rpow_zero,one_smul]
      change 𝓕⁻ ((𝓕 f : SchwartzMap E ℂ) : E → ℂ) x = f x
      rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
    rw [hc] at hh
    apply hh.congr'
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with s hs
    exact congrFun (inverse_multiplier hs.1 hs.2 he f) x
  · have hh := multiplierLimit (𝓕 f) x (tendsto_id.mono_left nhdsWithin_le_nhds)
      (Ioo_mem_nhdsLT zero_lt_one)
    rw [multiplierOne] at hh
    apply hh.congr'
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with s hs
    exact congrFun (inverse_multiplier hs.1 hs.2 he f) x

#print axioms fractionalEndpointLimits

end NonLocalLib.Application.F7
