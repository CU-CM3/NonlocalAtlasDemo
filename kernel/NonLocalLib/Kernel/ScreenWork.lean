module
public import NonLocalLib.Kernel.OpenLineParts
public import NonLocalLib.Kernel.SpecialSections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrated variation controls directional work on an open set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit (Test)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {D : Set E} {v φ : E → ℝ}

/-- The variation of the slices admits an integrable envelope.
The choice of representatives on a null family of lines is irrelevant. -/
def SectionVariation (D : Set E) (v : E → ℝ) (e : E) : Prop :=
  ∃ G : Screen e → ℝ, Integrable G volume ∧
    ∀ᵐ z : Screen e ∂volume, ∃ S f g,
      SpecialLine (chord D e z) S (v ∘ point e z) f g ∧ lineVariation S f g ≤ G z

def screenTest (he : ‖e‖ = 1) (hd : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ D) (z : Screen e) :
    Test (chord D e z) := by
  have hl : tsupport (φ ∘ point e z) ⊆ point e z ⁻¹' tsupport φ :=
    closure_minimal (fun _ hx => subset_tsupport φ hx)
      ((isClosed_tsupport _).preimage (isometry_point he z).continuous)
  refine ⟨φ ∘ point e z,fun t => fderiv ℝ φ (point e z t) e,?_,?_,?_,
    hl.trans (preimage_mono ht)⟩
  · intro t
    have hh : HasDerivAt (point e z) e t := by
      unfold point
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add z.val
    exact (hd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hh
  · exact ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (isometry_point he z).continuous
  exact ((isometry_point he z).isClosedEmbedding.isCompact_preimage hc).of_isClosed_subset
    (isClosed_tsupport _) hl

theorem split_open_work (he : ‖e‖ = 1) (ho : IsOpen D) (hv : IntegrableOn v D) :
    (∫ x in D, v x) = ∫ z : Screen e, ∫ t in chord D e z, v (point e z t) := by
  rw [← integral_indicator ho.measurableSet,
    split_integral he (hv.integrable_indicator ho.measurableSet)]
  apply integral_congr_ae
  filter_upwards with z
  rw [chord,← integral_indicator (ho.preimage (isometry_point he z).continuous).measurableSet]
  rfl

theorem SectionVariation.work (h : SectionVariation D v e)
    (he : ‖e‖ = 1) (ho : IsOpen D) (hv : IntegrableOn v D) :
    ∃ C : ℝ, ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∀ x, |φ x| ≤ 1) → |∫ x in D, v x * fderiv ℝ φ x e| ≤ C := by
  obtain ⟨G,hG,h⟩ := h
  refine ⟨∫ z, G z,fun φ hd hc ht hp => ?_⟩
  have hi : IntegrableOn (fun x => v x * fderiv ℝ φ x e) D :=
    integrable_times_test hv ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hc.fderiv_apply ℝ e)
  rw [split_open_work he ho hi,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hG
  filter_upwards [h] with z hz
  obtain ⟨S,f,g,hs,hv⟩ := hz
  rw [Real.norm_eq_abs]
  exact (hs.bound (screenTest he hd hc ht z) (fun _ => hp _)).trans hv

#print axioms split_open_work
#print axioms SectionVariation.work

end NonLocalLib.Kernel.Slicing
