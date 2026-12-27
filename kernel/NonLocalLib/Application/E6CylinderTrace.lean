module

public import NonLocalLib.Application.E6CylinderRay
public import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A trace bound on every bounded open set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E5Harmonic E6Continue.Column

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {σ : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u v : Space E → ℝ}
local notation "m" => μ.restrict Ω

theorem shear (μ : Measure E) [μ.IsAddHaarMeasure] (v : E) :
    MeasurePreserving (fun z : E × ℝ => (z.1+z.2 • v,z.2))
      (μ.prod vertical) (μ.prod vertical) := by
  have H : MeasurePreserving (fun z : ℝ × E => (z.1,z.2+z.1 • v))
      (vertical.prod μ) (vertical.prod μ) :=
    (MeasurePreserving.id vertical).skew_product (g := fun t x => x + t • v)
      (measurable_snd.add (measurable_fst.smul measurable_const))
      (Eventually.of_forall fun t => (measurePreserving_add_right μ (t • v)).map_eq)
  exact Measure.measurePreserving_swap.comp (H.comp Measure.measurePreserving_swap)

theorem norm_lift (hσ : σ ∈ Ioo (0:ℝ) 2) (hu : Core Ω u) :
    ‖lift μ hσ hu‖^2 = ∫ z, ‖field σ u z‖^2 ∂μ.prod vertical := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lift_ae (μ := μ) hσ hu] with z hz
  rw [hz,real_inner_self_eq_norm_sq]

theorem line_control (hσ : σ ∈ Ioo (0:ℝ) 2) (hu : Core Ω u) (v : E)
    (hx : ∀ x ∈ Ω, x+v ∉ Ω) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    (∫ x, foot u x ^ 2 ∂m) ≤ factor σ * ‖slope v‖^2 * ‖lift μ hσ hu‖^2 := by
  let f := fun z : E × ℝ => ‖field σ u z‖^2
  let T := fun z : E × ℝ => (z.1+z.2 • v,z.2)
  have hp : MeasurePreserving T (μ.prod vertical) (μ.prod vertical) := shear μ v
  have hi : Integrable f (μ.prod vertical) := (hu.energy_mem hσ).integrable_norm_pow (by norm_num)
  have hT : Integrable (f ∘ T) (μ.prod vertical) := hp.integrable_comp_of_integrable hi
  have h₁ : (∫ z, (f ∘ T) z ∂μ.prod vertical) = ∫ z, f z ∂μ.prod vertical := by
    have a : AEStronglyMeasurable f (Measure.map T (μ.prod vertical)) := by
      rw [hp.map_eq]
      exact hi.aestronglyMeasurable
    simp only [Function.comp_apply]
    rw [← integral_map hp.measurable.aemeasurable a,hp.map_eq]
  have h₂ := hT.integral_prod_left
  have hf : Integrable (fun x => foot u x ^ 2) m :=
    (foot_mem (μ := μ) hb hu 2).integrable_sq
  have hC := mul_nonneg (factor_pos σ).le (sq_nonneg ‖slope v‖)
  rw [norm_lift,← h₁,integral_prod _ hT]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s := Ω) h₂ (Eventually.of_forall fun _ =>
      integral_nonneg fun _ => sq_nonneg _)) hC)
  rw [← integral_const_mul]
  apply integral_mono_ae hf (h₂.restrict.const_mul _)
  filter_upwards [ae_restrict_mem ho.measurableSet,hT.prod_right_ae.filter_mono
    (ae_mono Measure.restrict_le_self)] with x h₀ h'
  refine (segment hσ hu x v (hx x h₀)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have H := setIntegral_le_integral (s := Ioc (0:ℝ) 1) h'
    (Eventually.of_forall fun _ => sq_nonneg _)
  rw [show vertical = volume.restrict (Ioi (0:ℝ)) from rfl,
    Measure.restrict_restrict_of_subset (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1)] at H
  exact H

variable [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem escapes (hb : Bornology.IsBounded Ω) : ∃ v, ∀ x ∈ Ω, x+v ∉ Ω := by
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0:E)
  obtain ⟨v,hv⟩ := NormedSpace.exists_lt_norm ℝ E (R+R)
  refine ⟨v,fun x hx h => hv.not_ge ?_⟩
  have h₁ := hR hx
  have h₂ := hR h
  rw [mem_closedBall,dist_zero_right] at h₁ h₂
  simpa using (norm_sub_le (x+v) x).trans (add_le_add h₂ h₁)

def traceTest (μ : Measure E) [μ.IsAddHaarMeasure] (hb : Bornology.IsBounded Ω)
    (hu : Core Ω u) : Lp ℝ 2 (μ.restrict Ω) :=
  (foot_mem hb hu 2).toLp _

omit [Nontrivial E] in
theorem traceTest_ae (hb : Bornology.IsBounded Ω) (hu : Core Ω u) :
    ⇑(traceTest μ hb hu) =ᵐ[m] foot u :=
  (foot_mem hb hu 2).coeFn_toLp

theorem trace_bound (μ : Measure E) [μ.IsAddHaarMeasure]
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hσ : σ ∈ Ioo (0:ℝ) 2) :
    ∃ C > (0:ℝ), ∀ {u}, (hu : Core Ω u) →
      ‖traceTest μ hb hu‖ ≤ C * ‖lift μ hσ hu‖ := by
  obtain ⟨v,hv⟩ := escapes hb
  let C := factor σ * ‖slope v‖^2
  have hC : 0 ≤ C := mul_nonneg (factor_pos _).le (sq_nonneg _)
  refine ⟨Real.sqrt C + 1,by positivity,?_⟩
  intro u hu
  have he : ‖traceTest μ hb hu‖^2 = ∫ x in Ω, foot u x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [traceTest_ae (μ := μ) hb hu] with x hx
    rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,mul_pow,Real.sq_sqrt hC]
  exact line_control hσ hu v hv ho hb

end NonLocalLib.Application.E6Cylinder
