module
public import NonLocalLib.Kernel.SectionField
public import NonLocalLib.Kernel.SegmentEnvelope
public import NonLocalLib.Kernel.TestTube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A locally dominating transverse function built from sectional variation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {a b t : ℝ} {v : E → ℝ} {G : Screen e → ℝ} {z : Screen e}

variable {w : E → ℝ}

def belt (D : Set E) (e : E) (a b : ℝ) : Set E :=
  {x | screenMap e x ∈ tube D e a b ∧ ⟪e,x⟫ ∈ Ioo a b}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem belt_open (ho : IsOpen D) (e : E) (a b : ℝ) : IsOpen (belt D e a b) :=
  ((tube_open ho e a b).preimage (screenMap e).continuous).inter
    (isOpen_Ioo.preimage (innerSL ℝ e).continuous)

theorem tube_envelope (ho : IsOpen D) (he : ‖e‖ = 1)
    (F : SectionField D w e) (hv : Measurable v) (hi : Integrable v volume)
    (hv' : w =ᵐ[volume.restrict D] v) (a b : ℝ) :
    ∃ G : Screen e → ℝ, Integrable G volume ∧
      ∀ᵐ x ∂volume, x ∈ belt D e a b → ‖v x‖ ≤ G (screenMap e x) := by
  let g := fun z : Screen e => 2 * F.majorant z + (b-a)⁻¹ * ∫ s, ‖v (point e z s)‖
  have hg : Integrable g volume :=
    (F.finite.const_mul 2).add ((split_integrable he hi.norm).integral_prod_right.const_mul _)
  let G := hg.aestronglyMeasurable.mk g
  have hm : Measurable G := hg.aestronglyMeasurable.measurable_mk
  refine ⟨G,hg.congr hg.aestronglyMeasurable.ae_eq_mk,?_⟩
  have hp : MeasurableSet {x | x ∈ belt D e a b → ‖v x‖ ≤ G (screenMap e x)} := by
    simp only [imp_iff_not_or]
    exact (belt_open ho e a b).measurableSet.compl.union
      (measurableSet_le hv.norm (hm.comp (screenMap e).continuous.measurable))
  let φ := (frame he) ∘ (Prod.swap : Screen e × ℝ → ℝ × Screen e)
  have hf : MeasurePreserving φ (volume.prod volume) volume :=
    (frame_volume he).comp Measure.measurePreserving_swap
  have hq := hf.quasiMeasurePreserving.ae ((ae_restrict_iff' ho.measurableSet).mp hv')
  apply (show (∀ᵐ x ∂volume, x ∈ belt D e a b → ‖v x‖ ≤ G (screenMap e x)) ↔
    ∀ᵐ x ∂volume.prod volume, φ x ∈ belt D e a b → ‖v (φ x)‖ ≤ G (screenMap e (φ x)) from
      (by simpa [hf.map_eq] using ae_map_iff (μ:=volume.prod volume) hf.measurable.aemeasurable hp)).mpr
  apply (Measure.ae_prod_iff_ae_ae (hp.preimage hf.measurable)).mpr
  filter_upwards [F.law,(split_integrable he hi).prod_left_ae,
    Measure.ae_ae_of_ae_prod hq,hg.aestronglyMeasurable.ae_eq_mk] with y hy hy' heq hg'
  simp only [φ,Function.comp_apply,Prod.swap_prod_mk,frame_apply,belt,mem_ofPred_eq,screen_point,
    height he]
  by_cases hz : y ∈ tube D e a b ∧ a < b
  · have hs : Icc a b ⊆ chord D e y := fun _ ht => hz.1 _ ht
    simp only [φ,Function.comp_apply,Prod.swap_prod_mk,frame_apply] at heq
    have hh := section_envelope (v := v ∘ point e y) hy.1 hs hz.2 hy'
      (heq.mono fun t ht h => ht (hs h)) hy.2
    filter_upwards [hh] with t ht h
    exact (ht (Ioo_subset_Icc_self h.2)).trans_eq hg'
  exact Eventually.of_forall fun t ht => (hz ⟨ht.1,ht.2.1.trans ht.2.2⟩).elim

#print axioms belt_open
#print axioms tube_envelope

end NonLocalLib.Kernel.Slicing
