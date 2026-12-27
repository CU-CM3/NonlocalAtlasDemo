module

public import NonLocalLib.Application.E6CylinderCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite weighted energy and free bottom traces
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

/-- Unweighted L² coordinates for the norm in (3.7) without its
positive normalization. -/
abbrev Bulk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) := Lp (Space E) 2 (μ.prod vertical)

theorem weight_product {G : E × ℝ → ℝ} (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : Continuous G)
    (hk : HasCompactSupport G) :
    Integrable (fun z => z.2^(1-σ) * G z) (μ.prod vertical) := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hc
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : E × ℝ)
  let D := max R 1
  have hd : 0 ≤ D := le_trans zero_le_one (le_max_right _ _)
  have hv : IntegrableOn (fun y : ℝ => y^(1-σ)) (Ioc 0 D) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [hσ.2]))
  have hw := ((integrable_indicator_iff measurableSet_Ioc).mpr hv).restrict (s := Ioi 0)
  have ha : IntegrableOn (fun _ => M) (closedBall (0:E) D) μ :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have hA := (integrable_indicator_iff measurableSet_closedBall).mpr ha
  refine (hA.mul_prod hw).mono' ((measurable_snd.pow_const (1-σ)).mul hc.measurable).aestronglyMeasurable ?_
  have hpos : ∀ᵐ z ∂μ.prod vertical, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hpos] with z hz
  have h₀ := Real.rpow_nonneg hz.le (1-σ)
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM z)
  by_cases h : G z = 0
  · rw [h,mul_zero,norm_zero]
    exact mul_nonneg (indicator_nonneg (fun _ _ => hM') _)
      (indicator_nonneg (s := Ioc (0:ℝ) D) (f := fun y => y^(1-σ))
        (fun _ hx => Real.rpow_nonneg hx.1.le _) _)
  have hd' : ‖z‖ ≤ D := by
    have k := hR (subset_tsupport G h)
    rw [mem_closedBall,dist_zero_right] at k
    exact k.trans (le_max_left _ _)
  have h₁ : z.1 ∈ closedBall (0:E) D := by
    rw [mem_closedBall,dist_zero_right]
    exact (norm_fst_le z).trans hd'
  have h₂ : z.2 ∈ Ioc 0 D :=
    ⟨hz,(le_abs_self _).trans ((norm_snd_le z).trans hd')⟩
  rw [indicator_of_mem h₁,indicator_of_mem h₂,norm_mul,Real.norm_of_nonneg h₀,mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM z) h₀

theorem Core.energy_mem (hσ : σ ∈ Ioo (0:ℝ) 2) (hu : Core Ω u) :
    MemLp (field σ u) 2 (μ.prod vertical) := by
  let v := fun z : E × ℝ => ∇ u (WithLp.toLp 2 z)
  have hc : Continuous v := hu.grad_cont.comp (WithLp.prod_continuous_toLp 2 E ℝ)
  have hk : HasCompactSupport v :=
    hu.grad_compact.comp_homeomorph (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toHomeomorph
  have hm : Measurable (field σ u) :=
    (measurable_snd.pow_const (1-σ)).sqrt.smul hc.measurable
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  apply (weight_product (μ := μ) hσ (hc.norm.mul hc.norm) (hk.norm.mul_right (f' := fun z => ‖v z‖))).congr
  have hpos : ∀ᵐ z ∂μ.prod vertical, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hpos] with z hz
  simp only [field,v,Pi.mul_apply,← sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,weight,
    Real.sq_sqrt (Real.rpow_nonneg hz.le _)]

def lift (μ : Measure E) [μ.IsAddHaarMeasure] (hσ : σ ∈ Ioo (0:ℝ) 2)
    (hu : Core Ω u) : Bulk μ :=
  (hu.energy_mem (μ := μ) hσ).toLp _

theorem lift_ae (hσ : σ ∈ Ioo (0:ℝ) 2) (hu : Core Ω u) :
    ⇑(lift μ hσ hu) =ᵐ[μ.prod vertical] field σ u :=
  (hu.energy_mem hσ).coeFn_toLp

theorem foot_mem (hb : Bornology.IsBounded Ω) (hu : Core Ω u) (q : ℝ≥0∞) :
    MemLp (foot u) q m := by
  let _ : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨M,hM⟩ := hu.compact.exists_bound_of_continuous hu.smooth.continuous
  exact MemLp.of_bound hu.foot_cont.aestronglyMeasurable M
    (Eventually.of_forall fun x => hM (base x))

end NonLocalLib.Application.E6Cylinder
