module

public import NonLocalLib.Application.E6CylinderLimit
public import NonLocalLib.Application.E6ContinueEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong convergence of bounded signed powers on the finite base
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

open E6Mild (Resolver)
open E6StepMoment NonLocalLib.Kernel ContractiveExtension ImplicitFlow
open E6Continue.Clock (mu mu_pos)
open E6EulerConvergence (Approx)
open E6EulerDefect (loss)

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {m h c B : ℝ} {f g : bounded ν} {J : Resolver ν}

abbrev Base {X : Type*} [MeasurableSpace X] (ν : Measure X) := Lp ℝ 2 ν

theorem in_base (hm : 0 < m) (f : bounded ν) : MemLp (fun x => pressure m (f.val x)) 2 ν := by
  obtain ⟨M,hM,hb⟩ := E6StepMoment.bound f
  apply MemLp.of_bound ((E6Continue.pcontinuous hm).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable _)) (M^m)
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,magnitude hm]
  exact Real.rpow_le_rpow (abs_nonneg _) hx hm.le

def state (hm : 0 < m) (f : bounded ν) : Base ν := (in_base hm f).toLp _

abbrev data (f : bounded ν) : Base ν := state one_pos f

theorem state_ae (hm : 0 < m) (f : bounded ν) :
    ⇑(state hm f) =ᵐ[ν] fun x => pressure m (f.val x) := (in_base hm f).coeFn_toLp

theorem data_ae (f : bounded ν) : ⇑(data f) =ᵐ[ν] ⇑f.val := by
  filter_upwards [state_ae one_pos f] with x hx
  rw [data,hx,E6Mild.identity]

def size {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] (B : ℝ) :=
  (measureUnivNNReal ν : ℝ) ^ ((2:ℝ≥0∞).toReal⁻¹) * B

theorem bounded_state (hm : 0 < m) (hB : 0 ≤ B) (hf : Cap ν f.val B) :
    ‖state hm f‖ ≤ size ν (B^m) := by
  apply Lp.norm_le_of_ae_bound (Real.rpow_nonneg hB _)
  filter_upwards [state_ae hm f,hf] with x hx hx'
  rw [hx,Real.norm_eq_abs,magnitude hm]
  exact Real.rpow_le_rpow (abs_nonneg _) hx' hm.le

theorem bounded_data (hB : 0 ≤ B) (hf : Cap ν f.val B) : ‖data f‖ ≤ size ν B := by
  simpa only [Real.rpow_one] using bounded_state one_pos hB hf

theorem strong_of_point {F : ℕ → Base ν} {G : Base ν} {D : ℝ}
    (hf : ∀ n, ∀ᵐ x ∂ν, ‖F n x‖ ≤ D) (hg : ∀ᵐ x ∂ν, ‖G x‖ ≤ D)
    (he : ∀ᵐ x ∂ν, Tendsto (fun i => F i x) atTop (𝓝 (G x))) :
    Tendsto F atTop (𝓝 G) := by
  have ht : Tendsto (fun n => ∫ x, ‖F n x - G x‖^2 ∂ν) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (D+D)^2)
      (fun n => (((Lp.stronglyMeasurable (F n)).measurable.sub
        (Lp.stronglyMeasurable G).measurable).norm.pow_const (2:ℕ)).aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [hf n,hg] with x hx hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hx hy)) 2
    filter_upwards [he] with x hx
    simpa using ((hx.sub_const (G x)).norm.pow 2)
  rw [integral_zero] at ht
  have h₁ := ht.sqrt
  rw [Real.sqrt_zero] at h₁
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine h₁.congr' (Eventually.of_forall fun n => ?_)
  have hx : (∫ x, ‖F n x - G x‖^2 ∂ν) = ‖F n - G‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F n) G] with x hx
    rw [real_inner_self_eq_norm_sq,hx,Pi.sub_apply]
  rw [hx,Real.sqrt_sq (norm_nonneg _)]

theorem strong {F : ℕ → bounded ν} (hm : 0 < m)
    (hf : ∀ n, Cap ν (F n).val B)
    (ht : Tendsto (fun n => (F n).val) atTop (𝓝 f.val)) :
    Tendsto (fun n => state hm (F n)) atTop (𝓝 (state hm f)) := by
  have bd (v : bounded ν) (hv : Cap ν v.val B) : ∀ᵐ x ∂ν, ‖state hm v x‖ ≤ B^m := by
    filter_upwards [state_ae hm v,hv] with x h₁ h₂
    rw [h₁,Real.norm_eq_abs,magnitude hm]
    exact Real.rpow_le_rpow (abs_nonneg _) h₂ hm.le
  have hf' := E6StepIteration.closed ht (Eventually.of_forall hf)
  apply tendsto_of_subseq_tendsto
  intro a ha
  obtain ⟨b,_,hb⟩ := (tendstoInMeasure_of_tendsto_Lp (ht.comp ha)).exists_seq_tendsto_ae
  refine ⟨b,strong_of_point (fun n => bd _ (hf (a (b n)))) (bd _ hf') ?_⟩
  filter_upwards [hb,ae_all_iff.mpr (fun n => state_ae hm (F n)),state_ae hm f] with x hx hy hz
  rw [hz]
  exact (((E6Continue.pcontinuous hm).tendsto _).comp hx).congr'
    (Eventually.of_forall fun n => (hy (a (b n))).symm)

end NonLocalLib.Application.E6Cylinder
