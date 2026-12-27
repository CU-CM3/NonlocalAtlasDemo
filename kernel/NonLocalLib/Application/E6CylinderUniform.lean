module

public import NonLocalLib.Application.E6CylinderSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform approximation on a fixed compact set in the weighted norm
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
local notation "ν₀" => μ.restrict Ω

variable {hσ : σ ∈ Ioo (0:ℝ) 2} {K : Set (Space E)}

theorem Regular.energy (hσ : σ ∈ Ioo (0:ℝ) 2) (hu : Regular Ω u) :
    MemLp (field σ u) 2 (μ.prod vertical) := by
  let v := fun z : E × ℝ => ∇ u (WithLp.toLp 2 z)
  have hc : Continuous v :=
    ((InnerProductSpace.toDual ℝ (Space E)).symm.continuous.comp
      (hu.smooth.continuous_fderiv one_ne_zero)).comp (WithLp.prod_continuous_toLp 2 E ℝ)
  have h₁ : HasCompactSupport (∇ u) :=
    (hu.compact.fderiv ℝ).comp_left (show (InnerProductSpace.toDual ℝ (Space E)).symm 0 = 0
      from map_zero _)
  have hk : HasCompactSupport v :=
    h₁.comp_homeomorph (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toHomeomorph
  have hm : Measurable (field σ u) :=
    (measurable_snd.pow_const (1-σ)).sqrt.smul hc.measurable
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  apply (weight_product (μ := μ) hσ (hc.norm.mul hc.norm)
    (hk.norm.mul_right (f' := fun z => ‖v z‖))).congr
  have hpos : ∀ᵐ z ∂μ.prod vertical, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hpos] with z hz
  simp only [field,v,Pi.mul_apply,← sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,weight,
    Real.sq_sqrt (Real.rpow_nonneg hz.le _)]

theorem envelope (μ : Measure E) [μ.IsAddHaarMeasure] (hσ : σ ∈ Ioo (0:ℝ) 2) (hK : IsCompact K) :
    ∃ D : Lp ℝ 2 (μ.prod vertical),
      ∀ᵐ z ∂μ.prod vertical, WithLp.toLp 2 z ∈ K → D z = weight σ z.2 := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:Space E)
  let A := max 1 R
  let φ : ContDiffBump (0:Space E) :=
    ⟨A,A+1,zero_lt_one.trans_le (le_max_left _ _),lt_add_one _⟩
  let f := fun z : E × ℝ => φ (WithLp.toLp 2 z)
  have hc : Continuous f := φ.continuous.comp (WithLp.prod_continuous_toLp 2 E ℝ)
  have hk : HasCompactSupport f := φ.hasCompactSupport.comp_homeomorph
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toHomeomorph
  let d := fun z : E × ℝ => weight σ z.2 * f z
  have hm : Measurable d := (measurable_snd.pow_const (1-σ)).sqrt.mul hc.measurable
  have hd : MemLp d 2 (μ.prod vertical) := by
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    apply (weight_product (μ := μ) hσ (hc.mul hc) (hk.mul_right (f' := f))).congr
    have hpos : ∀ᵐ z ∂μ.prod vertical, 0 < z.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hpos] with z hz
    simp only [d,Real.norm_eq_abs,sq_abs,mul_pow,weight,Real.sq_sqrt (Real.rpow_nonneg hz.le _),
      Pi.mul_apply,sq (f z)]
  refine ⟨hd.toLp _,?_⟩
  filter_upwards [hd.coeFn_toLp] with z hz
  intro hx
  have h' : WithLp.toLp 2 z ∈ closedBall (0:Space E) φ.rIn :=
    closedBall_subset_closedBall (le_max_right 1 R) (hR hx)
  rw [hz]
  simp only [d,f,φ.one_of_mem_closedBall h',mul_one]

omit [BorelSpace E] [MeasurableSpace E] in
theorem outside (hu : tsupport u ⊆ K) {z : E × ℝ} (hz : WithLp.toLp 2 z ∉ K) : field σ u z = 0 := by
  have hx : WithLp.toLp 2 z ∉ tsupport (fderiv ℝ u) :=
    fun hx => hz (hu (tsupport_fderiv_subset ℝ hx))
  rw [field,_root_.gradient,image_eq_zero_of_notMem_tsupport hx,map_zero,smul_zero]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem local_bound {D : Lp ℝ 2 (μ.prod vertical)} {U V : Bulk μ}
    (hd : ∀ᵐ z ∂μ.prod vertical, WithLp.toLp 2 z ∈ K → D z = weight σ z.2)
    (hu : tsupport u ⊆ K) (hv : tsupport v ⊆ K)
    (hU : ⇑U =ᵐ[μ.prod vertical] field σ u) (hV : ⇑V =ᵐ[μ.prod vertical] field σ v)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ x, ‖∇ u x-∇ v x‖ ≤ ε) :
    ‖U-V‖ ≤ ε * ‖D‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hd,hU,hV,Lp.coeFn_sub U V] with z hz h₁ h₂ h₃
  rw [h₃,Pi.sub_apply,h₁,h₂]
  by_cases h : WithLp.toLp 2 z ∈ K
  · rw [hz h,field,field,← smul_sub,norm_smul,mul_comm ε]
    exact mul_le_mul_of_nonneg_left (he _) (norm_nonneg _)
  rw [outside hu h,outside hv h,sub_self,norm_zero]
  exact mul_nonneg hε.le (norm_nonneg _)

end NonLocalLib.Application.E6Cylinder
