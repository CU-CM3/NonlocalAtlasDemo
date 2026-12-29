module
public import NonLocalLib.Kernel.ShiftedProfiles
public import NonLocalLib.Kernel.SlabFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single admissible height gives true perpendicular sections and an integrable variation bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {d : ℕ} {D : Set (Body d)} {v : Body d → ℝ} {e : Body d}

def slabPlace (e y : Body d) (t : ℝ) := y + t • e

def slabData (D : Set (Body d)) (v : Body d → ℝ) (e : Body d) :=
  ∃ G : Body d → ℝ, IntegrableOn G (NonLocalLib.Kernel.SliceLimit.slab e) ∧
    ∀ᵐ y ∂volume.restrict (NonLocalLib.Kernel.SliceLimit.slab e), controlledLine (slabPlace e y ⁻¹' D)
      (v ∘ slabPlace e y) (G y)

theorem slabPlace_point (e : Body d) (z : Screen e) (a : ℝ) :
    slabPlace e (point e z a) = point e z ∘ slide a := by
  funext t
  simp only [slabPlace,point,Function.comp_apply,slide,add_smul,add_assoc,add_comm (a • e)]

theorem slabData.sections (h : slabData D v e) (he : ‖e‖ = 1)
    (ho : IsOpen D) (hv : IntegrableOn v D) : SectionVariation D v e := by
  obtain ⟨G,hG,hP⟩ := h
  have hz := (slab_frame he).integrable_comp_of_integrable hG
  have hp := Measure.ae_ae_of_ae_prod ((slab_frame he).quasiMeasurePreserving.ae hP)
  have : (ae (volume.restrict (Ioo (0:ℝ) 1))).NeBot := by
    rw [ae_neBot,ne_eq,Measure.restrict_eq_zero,Real.volume_Ioo]
    simp
  obtain ⟨a,ha,hs⟩ := (hz.prod_right_ae.and hp).exists
  refine ⟨_,ha,?_⟩
  filter_upwards [hs,(split_integrable he (hv.integrable_indicator ho.measurableSet)).prod_left_ae]
    with z hc hi
  have hu : IsOpen (chord D e z) := ho.preimage (isometry_point he z).continuous
  have hw : IntegrableOn (v ∘ point e z) (chord D e z) :=
    hi.integrableOn.congr_fun (fun t ht => indicator_of_mem
      (show point e z t ∈ D from ht) v) hu.measurableSet
  simp only [Function.comp_apply,frame_apply,slabPlace_point] at hc ⊢
  exact controlledLine.unshift (a:=a) hu hw hc

#print axioms slabPlace_point
#print axioms slabData.sections

end NonLocalLib.Kernel.Slicing
