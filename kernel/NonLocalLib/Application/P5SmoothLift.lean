module

public import NonLocalLib.Application.P5EnergyForm
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P5 · All smooth test functions have finite energy

Use the local second moment on the difference set, without imposing
local integrability of the singular kernel itself.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.BondMinimum

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

open JumpSpace RadialMoment
open scoped ContDiff

theorem Region.pairs (h : Region Ω U ρ) :
    Integrable (fun p : V d × V d => ‖p.2-p.1‖ ^ 2 * ρ ‖p.2-p.1‖) (both Ω) := by
  have : IsFiniteMeasure (fieldMeasure Ω) := isFiniteMeasure_restrict.mpr h.bounded.measure_lt_top.ne
  obtain ⟨B,_,hb⟩ := h.bounded.exists_pos_norm_le
  let K := closedBall (0:V d) (B+B)
  let g (z : V d) := ‖z‖ ^ 2 * ρ ‖z‖
  let w (x y : V d) := K.indicator g (y-x)
  have hk : MeasurableSet K := measurableSet_closedBall
  have hi : Integrable (K.indicator g) volume :=
    (h.moment.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator hk
  have hw : StronglyMeasurable (Function.uncurry w) :=
    ((((measurable_id.norm.pow_const 2).mul (h.kernel.comp measurable_id.norm)).indicator hk).comp
      (measurable_snd.sub measurable_fst)).stronglyMeasurable
  have hp (z : V d) : 0 ≤ K.indicator g z :=
    indicator_nonneg (fun z _ => mul_nonneg (sq_nonneg _) (h.nonneg _ (norm_nonneg z))) z
  have hr (x) : Integrable (w x) (fieldMeasure Ω) := (hi.comp_sub_right x).integrableOn
  have ha (x) : Interaction.net (fieldMeasure Ω) w x ≤ ∫ z, K.indicator g z := by
    refine (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (fun y => hp (y-x))) (hi.comp_sub_right x)).trans_eq ?_
    exact integral_sub_right_eq_self _ x
  refine (weighted_endpoint hw (fun _ _ => hp _) hr ha (integrable_const (1:ℝ))).congr ?_
  filter_upwards [endpoints (ae_restrict_mem (μ:=volume) h.domain.measurableSet)] with p hp
  have hs : p.2-p.1 ∈ K := by
    rw [show K = closedBall (0:V d) (B+B) from rfl,mem_closedBall,dist_zero_right]
    exact (norm_sub_le _ _).trans (add_le_add (hb _ hp.2) (hb _ hp.1))
  exact (mul_one _).trans (indicator_of_mem hs g)

theorem Region.smooth_finite (h : Region Ω U ρ) {u : H Ω} (hu : u ∈ smoothCore Ω U) :
    Integrable (squareDensity ρ u) (both Ω) := by
  obtain ⟨f,hf,hk,_,he⟩ := hu
  obtain ⟨C,hC⟩ := hf.lipschitzWith_of_hasCompactSupport hk (by simp)
  have hm := (Lp.stronglyMeasurable u).measurable
  apply (h.pairs.const_mul ((C : ℝ)^2)).mono'
  · exact ((h.kernel.comp (measurable_snd.sub measurable_fst).norm).mul
      ((((hm.comp measurable_fst).sub (hm.comp measurable_snd)).inner
        projection_measurable.measurable).pow_const 2)).aestronglyMeasurable
  filter_upwards [endpoints he] with p hp
  have hu' : |⟪u p.1-u p.2,projection p⟫| ≤ (C : ℝ) * ‖p.2-p.1‖ := by
    rw [hp.1,hp.2,norm_sub_rev p.2]
    exact (axis_bound _ _).trans (hC.norm_sub_le _ _)
  have hw := h.nonneg ‖p.2-p.1‖ (norm_nonneg _)
  rw [squareDensity,Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _))]
  have hi := pow_le_pow_left₀ (abs_nonneg _) hu' 2
  rw [sq_abs,mul_pow] at hi
  exact (mul_le_mul_of_nonneg_left hi hw).trans_eq (by ring)

theorem Region.lift_test (h : Region Ω U ρ) {u : H Ω} (hu : u ∈ smoothCore Ω U) :
    ∃ v, disp Ω U ρ v = u := by
  obtain ⟨q,hq,_⟩ := ((energy_inner Ω h.kernel h.nonneg).2.1 u).mp (h.smooth_finite hu)
  let z : EnergySpace Ω ρ := ⟨WithLp.toLp 2 (u,q),hq⟩
  have hz : z ∈ (tests Ω U).comap (readField Ω ρ).toLinearMap := hu
  exact ⟨⟨z,subset_closure hz⟩,rfl⟩

end NonLocalLib.Application.P5
