module
public import NonLocalLib.Kernel.TestedFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving continuous tests on a bounded body
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Observation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]
variable {U : Set E} {u : ℕ → E → F} {w G : E → F} {t : ℕ → ℝ} {r M : ℝ}

theorem Tested.moving [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U)
    (hz : ∀ n y, y ∉ U → u n y = 0)
    (hu : ∀ n, Measurable (u n)) (hM : 0 ≤ M) (hb : ∀ n, ∀ᵐ y, ‖u n y‖ ≤ M)
    (hw : Tested U u) (x : E) (ht : ∀ n, 0 < t n) (hr : 0 < r)
    (hv : Tendsto t atTop (𝓝 r))
    (hg : Continuous G) (hs : HasCompactSupport G) :
    ∃ a, Tendsto (fun n => observed x (t n) G (u n)) atTop (𝓝 a) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hg
  let b (s : ℝ) (y : E) := G (s⁻¹ • (y-x))
  have hc (s) : Continuous (b s) := hg.comp (by fun_prop)
  obtain ⟨z,hz'⟩ := hw (b r) (hc r) ⟨C,fun _ => hC _⟩
  let H (s : ℝ) (n : ℕ) (y : E) := ⟪u n y,b s y⟫
  have hm (s n) : Measurable (H s n) := (continuous_fst.inner continuous_snd).measurable.comp
    ((hu n).prodMk (hc s).measurable)
  have he (s n) : ∀ᵐ y ∂volume.restrict U, ‖H s n y‖ ≤ M*C := by
    filter_upwards [ae_restrict_of_ae (hb n)] with y hy
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hy (hC _) (norm_nonneg _) hM)
  have hi (s n) : Integrable (H s n) (volume.restrict U) :=
    (integrable_const _).mono' (hm s n).aestronglyMeasurable (he s n)
  have hlim : Tendsto (fun n => ∫ y in U, H (t n) n y - H r n y) atTop (𝓝 0) := by
    rw [← integral_zero (μ := volume.restrict U) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => M*C + M*C)
      (fun n => ((hm _ n).sub (hm _ n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ?_) ?_
    · filter_upwards [he (t n) n,he r n] with y hy hx
      exact (norm_sub_le _ _).trans (add_le_add hy hx)
    filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hb)] with y hy
    have ht' : Tendsto (fun n => b (t n) y) atTop (𝓝 (b r y)) :=
      (hg.tendsto _).comp ((hv.inv₀ hr.ne').smul tendsto_const_nhds)
    have hl := ((ht'.sub_const (b r y)).norm.const_mul M)
    rw [sub_self,norm_zero,mul_zero] at hl
    refine squeeze_zero_norm (fun n => ?_) hl
    dsimp [H]
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hy n) (norm_nonneg _))
  simp_rw [integral_sub (hi _ _) (hi _ _)] at hlim
  have hf := hlim.add hz'
  simp only [H, zero_add,sub_add_cancel] at hf
  refine ⟨_,(((hv.pow (finrank ℝ E)).inv₀ (pow_ne_zero _ hr.ne')).mul hf).congr'
    (.of_forall fun n => ?_)⟩
  exact (observed_eq hU (hz n) G x (ht n)).symm

#print axioms Tested.moving

end NonLocalLib.Kernel.Observation
