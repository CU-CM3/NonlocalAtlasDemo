module

public import NonLocalLib.Application.E6CylinderCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identification of the trace of a weak limit by local strong convergence
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {F : ℕ → ℝ → H} {W : Curve H}
    {G : ℝ → Y} {s : Set ℝ}

theorem inner_int {μ : Measure ℝ} {f g : ℝ → Y} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun t => ⟪f t,g t⟫) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hg.toLp _)).congr ?_
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with t ht ht'
  rw [ht,ht']

variable [CompleteSpace H] [CompleteSpace Y]

theorem Converges.image_pair (hv : Converges F W) (T : H →L[ℝ] Y)
    (hs : MeasurableSet s) {g : ℝ → Y} (hg : MemLp g 2 (volume.restrict s)) :
    Tendsto (fun n => ∫ t in s, ⟪T (F n t),g t⟫) atTop
      (𝓝 (∫ t in s, ⟪T (W t),g t⟫)) := by
  have h₁ : MemLp (s.indicator g) 2 volume :=
    (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hg
  have h₂ := T.adjoint.comp_memLp (h₁.toLp _)
  have eq (b : ℝ → H) :
      (∫ t, ⟪b t,(T.adjoint ∘ ⇑(h₁.toLp _)) t⟫) = ∫ t in s, ⟪T (b t),g t⟫ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [h₁.coeFn_toLp] with t ht
    rw [Function.comp_apply,ht,ContinuousLinearMap.adjoint_inner_right]
    by_cases h : t ∈ s
    · simp only [indicator_of_mem h]
    simp only [indicator_of_notMem h,inner_zero_right]
  simpa only [eq] using hv _ h₂

theorem Converges.image (hv : Converges F W) (T : H →L[ℝ] Y)
    (hs : MeasurableSet s) [IsFiniteMeasure (volume.restrict s)]
    (hm : ∀ n, StronglyMeasurable (F n)) (hg : Continuous G)
    {M : ℝ} (hb : ∀ n t, t ∈ s → ‖T (F n t)‖ ≤ M)
    (ht : ∀ t ∈ s, Tendsto (fun n => T (F n t)) atTop (𝓝 (G t))) :
    ∀ᵐ t ∂volume.restrict s, T (W t) = G t := by
  let ν := volume.restrict s
  have ha : MemLp (T ∘ ⇑W) 2 ν := (T.comp_memLp W).restrict s
  have hG : MemLp G 2 ν := MemLp.of_bound hg.aestronglyMeasurable M (by
    filter_upwards [ae_restrict_mem hs] with t h
    exact le_of_tendsto (ht t h).norm (Eventually.of_forall fun n => hb n t h))
  let g := (T ∘ ⇑W)-G
  have hi : MemLp g 2 ν := ha.sub hG
  have h₁ := hv.image_pair T hs hi
  have h₂ : Tendsto (fun n => ∫ t in s, ⟪T (F n t),g t⟫) atTop
      (𝓝 (∫ t in s, ⟪G t,g t⟫)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => M * ‖g t‖)
      (fun n => (T.continuous.comp_stronglyMeasurable (hm n)).aestronglyMeasurable.inner
        hi.aestronglyMeasurable) ((hi.integrable (by norm_num)).norm.const_mul _) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem hs] with t h
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb n t h) (norm_nonneg _))
    filter_upwards [ae_restrict_mem hs] with t h
    exact (ht t h).inner tendsto_const_nhds
  have hz : (∫ t in s, ⟪g t,g t⟫) = 0 := by
    have he := tendsto_nhds_unique h₁ h₂
    simp only [g,Pi.sub_apply,inner_sub_left]
    exact (integral_sub (inner_int ha hi) (inner_int hG hi)).trans (sub_eq_zero.mpr he)
  have h₃ := (integral_eq_zero_iff_of_nonneg_ae
    (f := fun t => ⟪g t,g t⟫) (Eventually.of_forall fun _ => real_inner_self_nonneg)
    (inner_int hi hi)).mp hz
  filter_upwards [h₃] with t ht'
  rw [real_inner_self_eq_norm_sq,Pi.zero_apply] at ht'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht'))

end NonLocalLib.Application.E6Cylinder
