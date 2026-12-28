module

public import NonLocalLib.Application.I6FifthTube
public import NonLocalLib.Application.I6FifthTravel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration along the inward segments over a Lipschitz graph patch
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet
variable (U : Sheet d)

variable {δ : ℝ}

def entry (δ : ℝ) (z : Plane d) : Ray d := (z,δ • U.v)

def stream (δ : ℝ) := U.face.map (U.entry δ)

theorem entry_cont (δ : ℝ) : Continuous (U.entry δ) := by unfold entry; fun_prop

theorem along {f : Ray d → ℝ} (hc : Continuous f) (δ : ℝ) :
    Integrable f (U.stream δ) ∧
      (∫ z, f z ∂U.stream δ) = ∫ x, f (U.entry δ x) ∂U.face := by
  have hm := (U.entry_cont δ).measurable.aemeasurable (μ := U.face)
  rw [stream,integrable_map_measure hc.aestronglyMeasurable hm]
  have hi : IntegrableOn (f ∘ U.entry δ) U.patch U.face :=
    (hc.comp (U.entry_cont δ)).continuousOn.integrableOn_compact U.compact
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem U.face_ae] at hi
  exact ⟨hi,integral_map hm hc.aestronglyMeasurable⟩

theorem start {g : Plane d → ℝ} (hg : Continuous g) (δ : ℝ) :
    Integrable (fun z => g z.1) (U.stream δ) ∧
      (∫ z, g z.1 ∂U.stream δ) = ∫ x, g x ∂U.face := U.along (hg.comp continuous_fst) δ

theorem travel (g : Plane d → ℝ) (hδ : 0 ≤ δ) (z : Plane d) :
    δ * sample g (U.entry δ z) = ∫ r in Icc 0 δ, g (U.point (z,r)) := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun r => g (U.point (z,r))) δ
  rw [smul_eq_mul,mul_zero,mul_one,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hδ,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc] at he
  simpa only [sample,entry,walk,point,smul_smul,mul_comm δ] using he

theorem stream_volume {g : Plane d → ℝ} (hg : Continuous g) (hδ : 0 ≤ δ) :
    Integrable (sample g) (U.stream δ) ∧
      δ * (∫ z, sample g z ∂U.stream δ) = ∫ x in U.tube δ, g x := by
  let f := g ∘ U.point
  have hf : Continuous f := hg.comp U.point_cont
  have he : f ∘ U.graph = g := funext fun x => congrArg g (U.project x)
  have hi : Integrable f (U.face.prod (volume.restrict (Icc 0 δ))) := by
    rw [U.tube_law,integrable_map_measure hf.aestronglyMeasurable U.graph_cont.measurable.aemeasurable,he]
    exact hg.continuousOn.integrableOn_compact (U.tube_compact δ)
  obtain ⟨hs,hse⟩ := U.along (Hub.sample_cont hg) δ
  refine ⟨hs,?_⟩
  rw [hse,← integral_const_mul]
  simp_rw [U.travel g hδ]
  change (∫ z, ∫ r in Icc 0 δ, f (z,r) ∂volume ∂U.face) = _
  rw [← integral_prod f hi,U.tube_law,integral_map U.graph_cont.measurable.aemeasurable
    hf.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun x => congrFun he x)

#print axioms stream_volume

end Sheet

end NonLocalLib.Application.I6.Graded.Fifth
