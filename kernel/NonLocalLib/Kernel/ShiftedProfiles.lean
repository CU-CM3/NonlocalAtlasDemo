module
public import NonLocalLib.Kernel.FiniteProfile
public import NonLocalLib.Kernel.SlideProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer a finite weak profile at a displaced origin to the exact base point
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {U S : Set ℝ} {w f g : ℝ → ℝ} {t : ℝ}

def profileMass (R : Derivative U w) :=
  (∫ t in U, |R.g t|) + ∑ t ∈ R.J, |R.c t|

def controlledLine (U : Set ℝ) (w : ℝ → ℝ) (C : ℝ) : Prop :=
  ∃ R : Derivative U w, IntegrableOn (fun t => R.g t) U ∧ profileMass R ≤ C

theorem weak_profile_mass (ho : IsOpen U) (R : Derivative U w) :
    lineVariation (↑R.J) (U.indicator (fun x => R.g x)) R.c = profileMass R := by
  rw [lineVariation,profileMass,finite_count_sum]
  have hh : (fun t => ‖U.indicator (fun x => R.g x) t‖) =
      U.indicator (fun t => |R.g t|) := by
    funext t
    by_cases ht : t ∈ U <;> simp [ht]
  rw [hh,integral_indicator ho.measurableSet]
  simp only [Real.norm_eq_abs]

theorem controlledLine.unshift {C a : ℝ} (ho : IsOpen U) (hw : IntegrableOn w U)
    (h : controlledLine (slide a ⁻¹' U) (w ∘ slide a) C) :
    ∃ S f g, SpecialLine U S w f g ∧ lineVariation S f g ≤ C := by
  obtain ⟨R,hg,hc⟩ := h
  have hm : MeasurePreserving (slide a) volume volume := measurePreserving_add_right _ a
  have hi := (hm.integrableOn_comp_preimage (MeasurableEquiv.addRight a).measurableEmbedding).mpr hw
  have hu : IsOpen (slide a ⁻¹' U) := ho.preimage (continuous_id.add continuous_const)
  have hh := (special_of_weak hu hi R hg).translate (-a)
  have hs : slide (-a) ⁻¹' (slide a ⁻¹' U) = U := by
    ext t
    simp [slide]
  have hv : (w ∘ slide a) ∘ slide (-a) = w := by
    funext t
    simp [slide]
  rw [hs,hv] at hh
  refine ⟨_,_,_,hh,?_⟩
  rwa [slide_variation _ R.J.finite_toSet.measurableSet,weak_profile_mass hu]

#print axioms weak_profile_mass
#print axioms controlledLine.unshift

end NonLocalLib.Kernel.Slicing
