module
public import NonLocalLib.Kernel.SectionDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp density lower bounds on possibly nonmeasurable footprints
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

variable {L K σ δ η ε t s u : ℝ} {P : Set E} {z y : Screen e}

def fullBase (A : Set E) (x : E) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0:ℝ),
    (1-η)*volume.real (closedBall x r) ≤ volume.real (A ∩ closedBall x r)

theorem fullBase_ae (A : Set E) : ∀ᵐ x ∂volume, x ∈ A → fullBase A x := by
  filter_upwards [ae_imp_of_ae_restrict
    (Besicovitch.ae_tendsto_measure_inter_div volume A)] with x hx ha η hη
  have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (hx ha)
  simp only [Function.comp_def,ENNReal.toReal_div,ENNReal.toReal_one] at ht
  filter_upwards [self_mem_nhdsWithin,
    ht.eventually (lt_mem_nhds (show 1-η < 1 by linarith))] with r hr hb
  have hp : 0 < r := hr
  have hc : 0 < volume.real (closedBall x r) := by
    rw [Measure.addHaar_real_closedBall volume x hp.le]
    exact mul_pos (pow_pos hp _) (unit_ball_positive E)
  exact ((lt_div_iff₀ hc).mp hb).le

def screenBox (e : E) (z : Screen e) (t r : ℝ) :=
  {x : E | ⟪e,x⟫ ∈ Ioo (t-r) (t+r) ∧ screenMap e x ∈ closedBall z r}

omit [FiniteDimensional ℝ E] in
theorem screenBox_measurable (e : E) (z : Screen e) (t r : ℝ) :
    MeasurableSet (screenBox e z t r) :=
  (measurableSet_Ioo.preimage (innerSL ℝ e).continuous.measurable).inter
    (measurableSet_closedBall.preimage (screenMap e).continuous.measurable)

theorem screenBox_size (he : ‖e‖ = 1) (z : Screen e) (t r : ℝ) :
    volume (screenBox e z t r) = ENNReal.ofReal (2*r) * volume (closedBall z r) := by
  have hp : frame he ⁻¹' screenBox e z t r = Ioo (t-r) (t+r) ×ˢ closedBall z r := by
    ext ⟨u,y⟩
    simp only [mem_preimage,screenBox,mem_ofPred_eq,frame_apply,height he,screen_point,mem_prod]
  rw [← (frame_volume he).measure_preimage_emb (frame he).measurableEmbedding,
    hp,Measure.prod_prod,Real.volume_Ioo,show t+r-(t-r)=2*r by ring]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ball_screenBox (he : ‖e‖ = 1) (z : Screen e) (t r : ℝ) :
    ball (point e z t) r ⊆ screenBox e z t r := by
  intro x hx
  have h := mem_ball.mp hx
  have h' := abs_real_inner_le_norm e (x-point e z t)
  rw [inner_sub_right,height he,he,one_mul,← dist_eq_norm] at h'
  have hb := abs_lt.mp (h'.trans_lt h)
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  have hs := (ℝ ∙ e)ᗮ.norm_orthogonalProjectionOnto_apply_le (x-point e z t)
  change ‖screenMap e _‖ ≤ _ at hs
  rw [map_sub,screen_point,← dist_eq_norm,← dist_eq_norm] at hs
  exact hs.trans h.le

#print axioms fullBase_ae
#print axioms screenBox_measurable
#print axioms screenBox_size
#print axioms ball_screenBox

end NonLocalLib.Kernel.Slicing
