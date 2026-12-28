module

public import NonLocalLib.Application.H7FifthUnit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Addition and equality on the infinite contour
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue (b)
variable {j k m n : ℕ}
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application
open NonLocalLib.Application.H9Continue
variable {K d θ δ R : ℝ} {q : ℂ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : E →ₗ[ℂ] E} {g x₀ : E} {Y : ℕ → E} {smooth : Bool}
variable {T : E →ₗ[ℂ] E} {f : E}
  {F G P Q : ℂ → E} {C D M : ℝ}

def contourIntegrable (F : ℂ → E) (t θ : ℝ) :=
  IntegrableOn (paired t θ F) (Ioi t⁻¹) ∧
    IntegrableOn (circular t t⁻¹ F) (Icc (-θ) θ)

theorem full_integrability (h : comparison F G k t τ R θ r C) (a : Sector τ t⁻¹ R θ) :
    contourIntegrable G t θ := by
  refine ⟨?_,(circular_cont t h.full.2).integrableOn_Icc⟩
  have hi := ((h.controlled a).estimate (geometry_of_sector a)).1
  have hf := ((h.finite.paired t).integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
    (μ := volume) measurableSet_Ioc
  have he : (Ioi t⁻¹).indicator (paired t θ G) =
      fun r => (Ioc t⁻¹ R).indicator (paired t θ F) r - (differencePart t R θ F G).ray r := by
    funext r
    simp [differencePart]
  have hg : IntegrableOn ((Ioi t⁻¹).indicator (paired t θ G)) (Ioi (0:ℝ)) := by
    rw [he]
    exact hf.integrableOn.sub hi
  rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
    inter_eq_left.mpr (show Ioi t⁻¹ ⊆ Ioi (0:ℝ) from fun _ hr => a.radius.trans hr)] at hg
  exact hg

theorem full_add (hF : contourIntegrable F t θ) (hG : contourIntegrable G t θ) :
    fullContour t t⁻¹ θ (fun z => F z + G z) =
      fullContour t t⁻¹ θ F + fullContour t t⁻¹ θ G := by
  have hp : paired t θ (fun z => F z + G z) =
      fun r => paired t θ F r + paired t θ G r := by
    funext r
    simp only [paired,radial,smul_add]
    abel
  have hc : circular t t⁻¹ (fun z => F z + G z) =
      fun φ => circular t t⁻¹ F φ + circular t t⁻¹ G φ := by
    funext φ
    simp only [circular,smul_add]
  rw [fullContour,hp,hc,integral_add hF.1 hG.1,integral_add hF.2 hG.2,
    fullContour,fullContour,← smul_add]
  congr 1
  abel

theorem full_congr (A : Narrow K d θ) (ht : 0 < t)
    (he : ∀ z ∈ fullRegion θ, F z = G z) :
    fullContour t t⁻¹ θ F = fullContour t t⁻¹ θ G := by
  have hh := (pi_div_two_pos.trans A.angle).le
  have hp : (∫ r in Ioi t⁻¹, paired t θ F r) = ∫ r in Ioi t⁻¹, paired t θ G r := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hl := (inv_pos.mpr ht).trans (show t⁻¹ < r from hr)
    unfold paired radial
    rw [he _ ⟨r,θ,hl,(abs_of_nonneg hh).le,rfl⟩,
      he _ ⟨r,-θ,hl,by rw [abs_neg,abs_of_nonneg hh],rfl⟩]
  have hc : (∫ φ in Icc (-θ) θ, circular t t⁻¹ F φ) =
      ∫ φ in Icc (-θ) θ, circular t t⁻¹ G φ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with φ hφ
    rw [circular,circular,he _ ⟨_,φ,inv_pos.mpr ht,abs_le.mpr hφ,rfl⟩]
  rw [fullContour,fullContour,hp,hc]

#print axioms full_add
#print axioms full_congr

end NonLocalLib.Application.H7.Fifth
