module
public import NonLocalLib.Kernel.SectionNull
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outer-measure lower bounds at almost every base point and on the corresponding columns
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

def denseBase (A : Set E) (x : E) : Prop :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), (r ^ finrank ℝ E * volume.real (ball (0:E) 1))/2 ≤
    volume.real (A ∩ closedBall x r)

theorem unit_ball_positive (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < volume.real (ball (0:E) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' (by finiteness)

theorem ball_scaling (x : E) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ finrank ℝ E * volume.real (ball (0:E) 1) := by
  rw [Measure.real,Measure.addHaar_ball_of_pos _ _ hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

theorem almost_dense (A : Set E) : ∀ᵐ x ∂volume, x ∈ A → denseBase A x := by
  filter_upwards [ae_imp_of_ae_restrict
    (Besicovitch.ae_tendsto_measure_inter_div volume A)] with x hx ha
  have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (hx ha)
  simp only [Function.comp_def,ENNReal.toReal_div,ENNReal.toReal_one] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds
    (show (1:ℝ)/2 < 1 by norm_num))] with r hr hb
  have hp : 0 < r := hr
  rw [← Measure.addHaar_real_closedBall volume x hp.le]
  have hc : 0 < volume.real (closedBall x r) := by
    rw [Measure.addHaar_real_closedBall volume x hp.le]
    exact mul_pos (pow_pos hp _) (unit_ball_positive E)
  have hg : 1/2 < volume.real (A ∩ closedBall x r) / volume.real (closedBall x r) := hb
  linarith [(lt_div_iff₀ hc).mp hg]

theorem column_lower (he : ‖e‖ = 1) {Z : Set (Screen e)} {a : ℝ≥0∞}
    (h : ∀ z ∈ Z, a ≤ volume (chord A e z)) :
    a * volume Z ≤ volume A := by
  let Y := toMeasurable volume A
  have hm : MeasurableSet Y := measurableSet_toMeasurable _ _
  have hv : volume A = volume Y := (measure_toMeasurable A).symm
  rw [hv,← (frame_volume he).measure_preimage_emb (frame he).measurableEmbedding Y,
    Measure.prod_apply_symm (hm.preimage (frame he).measurable)]
  let F := fun z : Screen e => volume ((fun t => (t,z)) ⁻¹' (frame he ⁻¹' Y))
  have hf : Measurable F := measurable_measure_prodMk_right (hm.preimage (frame he).measurable)
  refine le_trans (mul_le_mul_right (measure_mono ?_) a)
    (mul_meas_ge_le_lintegral hf a)
  intro z hz
  apply (h z hz).trans
  apply measure_mono
  intro t ht
  change frame he (t,z) ∈ Y
  rw [frame_apply]
  exact subset_toMeasurable volume A ht

#print axioms unit_ball_positive
#print axioms ball_scaling
#print axioms almost_dense
#print axioms column_lower

end NonLocalLib.Kernel.Slicing
