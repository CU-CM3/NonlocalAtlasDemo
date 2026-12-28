module

public import NonLocalLib.Kernel.SobolevBandLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Compact physical restriction in Bessel coordinates

Cut frequencies off on a closed ball and then let its radius increase.
The norm of the discarded part is bounded by the Bessel weight at the
boundary. No boundary regularity of the observation set is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Kernel.FractionalObservation
open RadialDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {U W : Set E}

open scoped Classical

theorem window_compact (ho : MeasurableSet U) (hu : volume U ≠ ∞)
    (hw : MeasurableSet W) (hf : volume W ≠ ∞) :
    IsCompactOperator (window U W) := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (window U W).toLinearMap (show (0:ℝ) < 1 from zero_lt_one)).mpr
  refine ⟨_,?_,Subset.rfl⟩
  rw [isCompact_iff_isSeqCompact]
  intro z hz
  choose u hu' hz' using hz
  have hh : ∀ i, ‖u i‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hu'
  obtain ⟨x,hx,φ,hφ,ht⟩ := weak_ball u hh
  refine ⟨window U W x,⟨x,by rwa [Metric.mem_closedBall,dist_zero_right],rfl⟩,φ,hφ,?_⟩
  have a := window_limit ho hu hw hf (fun i => hh (φ i)) hx ht
  exact a.congr' (Eventually.of_forall fun i => hz' (φ i))

def truncated (s : ℝ) (U : Set E) (R : ℝ) : Data E →L[ℂ] Data E :=
  (window U (Metric.closedBall 0 R)).comp (L2Multiplier.op volume 1 (liftWeight s))

theorem tail_norm (hs : 0 < s) (ho : MeasurableSet U) {R : ℝ} (hR : 0 ≤ R) :
    ‖truncated s U R - restrictField s U‖ ≤ (1 + R^2)^(-s/2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  let y := L2Multiplier.op volume 1 (liftWeight s) u
  let W := Metric.closedBall (0:E) R
  have hw : MeasurableSet W := measurableSet_closedBall
  change ‖cut U (𝓕⁻ (cut W y) : Data E) - cut U (𝓕⁻ y : Data E)‖ ≤ _
  rw [← map_sub,← fourierInv_sub]
  refine (ContinuousLinearMap.le_of_opNorm_le _ ((mask_bound ho).op_norm volume) _).trans ?_
  rw [one_mul,← Lp.norm_fourier_eq (𝓕⁻ _),fourier_fourierInv_eq]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (cut W y) y,cut_ae hw y,(lift_bound hs.le).apply_ae u]
    with ξ he hz hy
  change y ξ = liftWeight s ξ * u ξ at hy
  rw [he,Pi.sub_apply,hz]
  split
  · rw [sub_self,norm_zero]
    positivity
  rename_i h
  rw [zero_sub,norm_neg,hy,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [liftWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hr : R < ‖ξ‖ := by simpa [W,Metric.mem_closedBall] using h
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)

theorem rellich (hs : 0 < s) (ho : MeasurableSet U) (hu : volume U ≠ ∞) :
    IsCompactOperator (restrictField s U) := by
  have hl : Tendsto (fun R : ℝ => (1 + R^2)^(-s/2)) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun R : ℝ => 1 + R^2) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
        (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
    simpa only [Function.comp_def,neg_div] using
      (tendsto_rpow_neg_atTop (show 0 < s/2 by positivity)).comp h₀
  have ht : Tendsto (truncated s U) atTop (𝓝 (restrictField s U)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun _ h => tail_norm hs ho h) hl
  apply isCompactOperator_of_tendsto ht
  filter_upwards with R
  exact (window_compact ho hu measurableSet_closedBall
    ((isCompact_closedBall (0 : E) R).measure_lt_top (μ := volume)).ne).comp_clm
      (L2Multiplier.op volume 1 (liftWeight s))

#print axioms rellich

end NonLocalLib.Kernel.FractionalObservation
