module

public import NonLocalLib.Kernel.RadialFourier
public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bessel coordinates for first and second order limits

The chart is the Fourier transform of the Bessel potential. Its inverse
is defined on every complex L² equivalence class and takes values in the
space of tempered distributions. The limiting component agrees with the
distributional derivative at every real order.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Real Filter Topology
open scoped SchwartzMap LineDeriv RealInnerProductSpace

namespace NonLocalLib.Kernel.RadialDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Decode weighted Fourier data at any real order. -/
def realize (t : ℝ) (u : Data E) : 𝓢'(E, ℂ) :=
  besselPotential E ℂ (-t) (𝓕⁻ (u : 𝓢'(E, ℂ)))

theorem realize_zero (u : Data E) :
    realize 0 u = (𝓕⁻ u : Data E) := by
  rw [realize, neg_zero, besselPotential_zero, ContinuousLinearMap.id_apply,
    Lp.fourierInv_toTemperedDistribution_eq]

theorem bessel_realize (t : ℝ) (u : Data E) :
    besselPotential E ℂ t (realize t u) = (𝓕⁻ u : Data E) := by
  rw [realize, besselPotential_besselPotential_apply, neg_add_cancel, besselPotential_zero,
    ContinuousLinearMap.id_apply, Lp.fourierInv_toTemperedDistribution_eq]

theorem mem_realize (t : ℝ) (u : Data E) : MemSobolev t 2 (realize t u) :=
  ⟨𝓕⁻ u, bessel_realize t u⟩

theorem exists_data {t : ℝ} {f : 𝓢'(E, ℂ)} (hf : MemSobolev t 2 f) :
    ∃ u : Data E, realize t u = f := by
  obtain ⟨v, hv⟩ := hf
  refine ⟨𝓕 v, ?_⟩
  rw [realize, besselPotential_neg_apply_eq_iff, Lp.fourierInv_toTemperedDistribution_eq,
    fourierInv_fourier_eq, hv]

theorem realize_injective (t : ℝ) : Function.Injective (realize (E := E) t) := by
  intro u v huv
  have h := congrArg (fun f => 𝓕 (besselPotential E ℂ t f)) huv
  simp only [bessel_realize, Lp.fourier_toTemperedDistribution_eq, fourier_fourierInv_eq] at h
  have hi : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  exact hi h

/-- Every H^t datum has exactly one weighted L² Fourier representative. -/
def sobolevEquiv (t : ℝ) : Data E ≃ {f : 𝓢'(E, ℂ) // MemSobolev t 2 f} :=
  Equiv.ofBijective (fun u => ⟨realize t u, mem_realize t u⟩)
    ⟨fun _ _ h => realize_injective t (congrArg Subtype.val h), fun f => by
      obtain ⟨u, hu⟩ := exists_data f.property
      exact ⟨u, Subtype.ext hu⟩⟩

/-- The chart norm of a difference is its physical Bessel potential norm. -/
theorem bessel_difference (t : ℝ) (u v : Data E) :
    besselPotential E ℂ t (realize t u - realize t v) =
      ((𝓕⁻ u - 𝓕⁻ v : Data E) : 𝓢'(E, ℂ)) ∧ ‖𝓕⁻ u - 𝓕⁻ v‖ = ‖u - v‖ := by
  constructor
  · rw [map_sub, bessel_realize, bessel_realize, ← Lp.toTemperedDistributionCLM_apply,
      ← Lp.toTemperedDistributionCLM_apply, ← Lp.toTemperedDistributionCLM_apply, map_sub]
  · rw [← fourierInv_sub, ← Lp.norm_fourier_eq (𝓕⁻ (u - v)), fourier_fourierInv_eq]

/-- A linear realization lets distributional formulas be assembled from components. -/
def realizeL (t : ℝ) : Data E →L[ℂ] 𝓢'(E, ℂ) :=
  besselPotential E ℂ (-t) ∘L fourierInvCLM ℂ 𝓢'(E, ℂ) ∘L
    Lp.toTemperedDistributionCLM ℂ volume 2

theorem realizeL_apply (t : ℝ) (u : Data E) : realizeL t u = realize t u := rfl

theorem realize_fourier (t : ℝ) (u : Data E) :
    𝓕 (realize t u) =
      smulLeftCLM ℂ (fun ξ => ((1 + ‖ξ‖ ^ 2) ^ (-t / 2) : ℝ)) (u : 𝓢'(E, ℂ)) := by
  rw [realize, fourier_besselPotential_eq_smulLeftCLM_fourier_apply, fourier_fourierInv_eq]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem local_factor (t : ℝ) (e ξ : E) :
    (((1 + ‖ξ‖ ^ 2) ^ (-(t - 1) / 2) : ℝ) : ℂ) * multiplier 1 (localCycles e) ξ =
      (2 * π * Complex.I) * (⟪ξ, e⟫ : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (-t / 2) : ℝ) : ℂ) := by
  have h : (1 + ‖ξ‖ ^ 2) ^ (-(t - 1) / 2) =
      weight ξ * (1 + ‖ξ‖ ^ 2) ^ (-t / 2) := by
    rw [weight, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [h, multiplier, Real.rpow_one, localCycles, real_inner_smul_right, real_inner_comm e ξ]
  push_cast
  have hn : (weight ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weight_pos ξ).ne'
  field_simp

/-- The chart multiplier recovers the weak derivative, including the
cycles-to-angular conversion in Mathlib's Fourier convention. -/
theorem realize_local (t : ℝ) {e : E} (he : ‖e‖ = 1) (u : Data E) :
    realize (t - 1) (localComponent e u) = ∂_{e} (realize t u) := by
  suffices h : 𝓕 (realize (t - 1) (localComponent e u)) = 𝓕 (∂_{e} (realize t u)) by
    simpa only [fourierInv_fourier_eq] using congrArg (fun f : 𝓢'(E, ℂ) => 𝓕⁻ f) h
  rw [realize_fourier, fourier_lineDerivOp_eq, realize_fourier]
  ext φ
  have hs (c : ℂ) (T : 𝓢'(E, ℂ)) : (c • T) φ = c * T φ := rfl
  simp only [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply, hs, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  unfold localComponent
  filter_upwards [(local_bound he).apply_ae u] with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp only [smul_eq_mul]
  have h := congrArg (fun z => z * φ ξ * u ξ) (local_factor t e ξ)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- Strong convergence in L² of both signs for every H¹ input. -/
theorem physical_limit {K : ℝ → ℝ → ℝ} (h : Shrinking E K) {e : E} (he : ‖e‖ = 1)
    {f : 𝓢'(E, ℂ)} (hf : MemSobolev 1 2 f) :
    ∃ u v : Data E, realize 1 u = f ∧ (v : 𝓢'(E, ℂ)) = ∂_{e} f ∧
      Tendsto (fun δ => 𝓕⁻ (component (K δ) e u)) (𝓝[>] 0) (𝓝 v) ∧
      Tendsto (fun δ => -𝓕⁻ (component (K δ) e u)) (𝓝[>] 0) (𝓝 (-v)) := by
  obtain ⟨u, rfl⟩ := exists_data hf
  have hh := moving_limit h he (tendsto_const_nhds (x := u))
  have hv : Tendsto (fun δ => 𝓕⁻ (component (K δ) e u)) (𝓝[>] 0)
      (𝓝 (𝓕⁻ (localComponent e u))) := continuous_fourierInv.continuousAt.tendsto.comp hh
  refine ⟨u, 𝓕⁻ (localComponent e u), rfl, ?_, hv, hv.neg⟩
  simpa only [sub_self, realize_zero] using realize_local 1 he u

end NonLocalLib.Kernel.RadialDerivative
