module
public import NonLocalLib.Kernel.SliceChord
public import NonLocalLib.Kernel.SampledDerivative
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reassembling almost everywhere convergence from linear sections
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}

theorem frame_ae (he : ‖e‖ = 1) {P : E → Prop} (hm : MeasurableSet {x | P x}) :
    (∀ᵐ x ∂volume, P x) ↔ ∀ᵐ z : Screen e ∂volume, ∀ᵐ t ∂volume, P (point e z t) := by
  let H : MeasurePreserving (fun p : Screen e × ℝ => frame he p.swap)
      (volume.prod volume) volume := (frame_volume he).comp Measure.measurePreserving_swap
  rw [← H.map_eq,ae_map_iff H.measurable.aemeasurable hm,
    Measure.ae_prod_iff_ae_ae (p := fun z : Screen e × ℝ => P (frame he z.swap))
      (hm.preimage H.measurable)]
  simp only [Prod.swap_prod_mk,frame_apply]

theorem frame_limit (he : ‖e‖ = 1) {U : Set E} (hU : IsOpen U)
    {F : ℕ → E → ℝ} {G : E → ℝ}
    (hF : ∀ n, Measurable (F n)) (hG : AEMeasurable G (volume.restrict U))
    (h : ∀ᵐ z : Screen e ∂volume, ∀ᵐ t ∂volume.restrict (chord U e z),
      Tendsto (fun n => F n (point e z t)) atTop (𝓝 (G (point e z t)))) :
    ∀ᵐ x ∂volume.restrict U, Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
  let g := hG.mk G
  have hg : ∀ᵐ z : Screen e ∂volume, ∀ᵐ t ∂volume, point e z t ∈ U →
      G (point e z t) = g (point e z t) := by
    have h := (ae_restrict_iff' hU.measurableSet).mp hG.ae_eq_mk
    have H := ((frame_volume he).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure (Screen e)))
        (ν := (volume : Measure ℝ)))).quasiMeasurePreserving.ae h
    simpa only [Function.comp_apply,Prod.swap_prod_mk,frame_apply] using Measure.ae_ae_of_ae_prod H
  have hT : ∀ᵐ x ∂volume, x ∈ U → Tendsto (fun n => F n x) atTop (𝓝 (g x)) := by
    refine (frame_ae he (hU.measurableSet.compl.union
      (measurableSet_tendsto_fun (l := atTop) hF hG.measurable_mk)) (P := fun x =>
        x ∉ U ∨ Tendsto (fun n => F n x) atTop (𝓝 (g x)))).mpr ?_ |>.mono ?_
    case refine_2 => exact fun x hx hu => hx.resolve_left (not_not.mpr hu)
    filter_upwards [h,hg] with z hz hg'
    have ho : IsOpen (chord U e z) := hU.preimage (isometry_point he z).continuous
    rw [ae_restrict_iff' ho.measurableSet] at hz
    filter_upwards [hz,hg'] with t ht heq
    by_cases hx : point e z t ∈ U
    · exact Or.inr (by rw [← heq hx]; exact ht hx)
    exact Or.inl hx
  filter_upwards [hG.ae_eq_mk,(ae_restrict_iff' hU.measurableSet).mpr hT] with x hx ht
  rw [hx]
  exact ht

#print axioms frame_ae
#print axioms frame_limit

end NonLocalLib.Kernel.Slicing
