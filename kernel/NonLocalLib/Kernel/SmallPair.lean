module
public import NonLocalLib.Kernel.ClippedLimit
public import NonLocalLib.Kernel.FrameLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From sectionwise limits to clipped convergence in the product
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {F : ℕ → X × Y → ℝ} {G : X × Y → ℝ}

theorem ae_on_pair (hF : ∀ n, Measurable (F n)) (hG : AEMeasurable G (μ.prod ν))
    (h : ∀ᵐ ξ ∂μ, ∀ᵐ x ∂ν, Tendsto (fun n => F n (ξ,x)) atTop (𝓝 (G (ξ,x)))) :
    ∀ᵐ p ∂μ.prod ν, Tendsto (fun n => F n p) atTop (𝓝 (G p)) := by
  have ht : ∀ᵐ p ∂μ.prod ν, Tendsto (fun n => F n p) atTop (𝓝 (hG.mk G p)) := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun hF hG.measurable_mk)]
    filter_upwards [h,Measure.ae_ae_of_ae_prod hG.ae_eq_mk] with ξ hξ he
    filter_upwards [hξ,he] with x hx heq
    rwa [← heq]
  filter_upwards [ht,hG.ae_eq_mk] with p hp he
  rwa [he]

theorem small_on_pair [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hF : ∀ n, Measurable (F n)) (hG : AEMeasurable G (μ.prod ν))
    (h : ∀ᵐ ξ ∂μ, ∀ᵐ x ∂ν, Tendsto (fun n => F n (ξ,x)) atTop (𝓝 (G (ξ,x)))) :
    Small (μ.prod ν) (fun n p => F n p - G p) := by
  have hm (n : ℕ) := ((hF n).aemeasurable.sub hG).aestronglyMeasurable
  refine ⟨hm,?_⟩
  have hc : Continuous clipped := by unfold clipped; fun_prop
  have hz : (0:ℝ) = ∫ _ : X × Y, (0:ℝ) ∂μ.prod ν := by simp
  rw [hz]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => hc.comp_aestronglyMeasurable (hm n)) (integrable_const _) ?_ ?_
  · exact fun n => .of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (clipped_nonneg _)]
      exact min_le_left _ _
  filter_upwards [ae_on_pair hF hG h] with x hx
  simpa only [sub_self,show clipped 0 = 0 by simp [clipped],Function.comp_def]
    using (hc.tendsto _).comp (hx.sub_const (G x))

#print axioms ae_on_pair
#print axioms small_on_pair

end NonLocalLib.Kernel.BondPassage
