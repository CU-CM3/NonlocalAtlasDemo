module
public import NonLocalLib.Kernel.RescaleBall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling the offset of a product integral without a change of integration order
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}
open scoped Pointwise

theorem density_first {R : Body d → ℝ≥0∞} (hm : Measurable R)
    (hf : ∀ x, R x < ∞) (μ ν : Measure (Body d)) [SFinite ν] (F : Pair d → ℝ) :
    (∫ y, F y ∂(μ.withDensity R).prod ν) = ∫ y, (R y.1).toReal * F y ∂μ.prod ν := by
  have hg : Measurable (1 : Body d → ℝ≥0∞) := measurable_const
  have h := prod_withDensity (μ := μ) (ν := ν) hm hg
  simp only [withDensity_one,Pi.one_apply,mul_one] at h
  rw [h,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun y : Pair d => R y.1) from hm.comp measurable_fst)
    (.of_forall fun y => hf y.1)]
  rfl

theorem scale_offset (he : 0 < ε) (ν : Measure (Body d)) [SFinite ν] (F : Pair d → ℝ) :
    (∫ y, F y ∂(volume.restrict (ball 0 ε)).prod ν) =
      ∫ y, ε ^ d * F (ε • y.1,y.2) ∂(volume.restrict (ball 0 1)).prod ν := by
  let c := ENNReal.ofReal ((ε^d)⁻¹)
  let e : Body d ≃ᵐ Body d := MeasurableEquiv.smul₀ ε he.ne'
  have h : MeasurePreserving e volume (c • volume) := by
    refine ⟨e.measurable,?_⟩
    change Measure.map (fun y : Body d => ε • y) volume = _
    rw [Measure.map_addHaar_smul volume he.ne',abs_of_pos (by positivity)]
    simp [c,Body]
  have he' : e '' ball 0 1 = ball 0 ε := by
    change ε • ball (0:Body d) 1 = _
    rw [smul_unitBall he.ne',Real.norm_of_nonneg he.le]
  have ha := h.restrict_image_emb e.measurableEmbedding (ball 0 1)
  rw [he',Measure.restrict_smul] at ha
  have hb := ha.prod (MeasurePreserving.id ν)
  rw [Measure.prod_smul_left] at hb
  have hc := hb.integral_comp (e.prodCongr (MeasurableEquiv.refl _)).measurableEmbedding F
  rw [integral_smul_measure,smul_eq_mul] at hc
  have hd : c.toReal = (ε^d)⁻¹ := ENNReal.toReal_ofReal (by positivity)
  rw [hd] at hc
  rw [integral_const_mul]
  exact (show _ = ε^d*((ε^d)⁻¹ * (∫ y, F y ∂(volume.restrict (ball 0 ε)).prod ν)) by field_simp).trans
    (congrArg (fun z => ε^d*z) hc).symm

#print axioms density_first
#print axioms scale_offset

end NonLocalLib.Kernel.BondPassage
