module
public import NonLocalLib.Kernel.SurfaceBudget
public import NonLocalLib.Kernel.LineJumps
public import NonLocalLib.Kernel.SurfaceSigns
public import NonLocalLib.Kernel.LocalJumps
public import NonLocalLib.Kernel.SliceReadings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · A planar scalar field with its SBV derivative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing Module
open NonLocalLib.Kernel.SliceLimit (Body jumps direction dir_unit transverse)
variable {q e : Body 2} {K a β : ℝ} {W : ℝ → ℝ} {c : ℝ≥0∞}
variable {D J : Set (Body 2)} {u : Body 2 → ℝ}

/-- SBV data in distributional form. J is the rectifiable jump carrier,
with normal N and signed nonzero difference of traces b. -/
structure Variation (D J : Set (Body 2)) (u : Body 2 → ℝ) where
  domain : IsOpen D
  integrable : IntegrableOn u D
  grad : Body 2 → Body 2
  density : IntegrableOn grad D
  normal : Body 2 → Body 2
  amplitude : Body 2 → ℝ
  inside : J ⊆ D
  cover : Oriented 1 J normal
  measurable : Measurable amplitude
  nonzero : ∀ x ∈ J, amplitude x ≠ 0
  finite : IntegrableOn amplitude J (surface 1 (Body 2))
  weak : ∀ e : Body 2, ‖e‖ = 1 → ∀ φ : Body 2 → ℝ,
    ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
    -(∫ x in D, u x * fderiv ℝ φ x e) =
      (∫ x in D, ⟪grad x,e⟫ * φ x) +
      ∫ x in J, amplitude x * ⟪normal x,e⟫ * φ x ∂surface 1 (Body 2)

theorem restrict_test (hD : IsOpen D) (v φ : Body 2 → ℝ) :
    (∫ x, D.indicator v x * φ x) = ∫ x in D, v x * φ x := by
  rw [← integral_indicator hD.measurableSet]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    by_cases hx : x ∈ D <;> simp [indicator,hx])

theorem Variation.directional (h : Variation D J u) (he : ‖e‖ = 1) :
    Directional 1 D J h.normal e (D.indicator u) (D.indicator (fun x => ⟪h.grad x,e⟫))
      (orientedValue h.normal e h.amplitude) := by
  have hf : IntegrableOn (fun x => ⟪h.grad x,e⟫) D := Integrable.inner_const h.density e
  refine ⟨h.domain,h.cover,h.inside,h.integrable.integrable_indicator h.domain.measurableSet,
    hf.integrable_indicator h.domain.measurableSet,sign_measurable h.cover.normal _ h.measurable,
    sign_integrable h.cover.normal ?_,?_⟩
  · refine Integrable.mul_bdd h.finite (dot_measurable h.cover.normal e).aestronglyMeasurable
      (c:=1) ?_
    filter_upwards [h.cover.unit_ae] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hx,he,one_mul])
  intro φ hp hc hs
  rw [restrict_test h.domain _ (fun x => fderiv ℝ φ x e),restrict_test h.domain _ φ,
    sign_test h.cover.normal]
  exact h.weak e he φ hp hc hs

theorem Variation.jumps_of_section (h : Variation D J u) (he : ‖e‖ = 1) :
    ∀ᵐ z : Screen e ∂volume, jumps (chord D e z) (u ∘ point e z) = chord J e z := by
  have hd : finrank ℝ (Body 2) = 1 + 1 := finrank_euclideanSpace_fin ..
  have hs : {x ∈ J | orientedValue h.normal e h.amplitude x ≠ 0} = J := by
    ext x
    rw [mem_ofPred_eq,sign_nonzero]
    exact and_iff_left_of_imp (h.nonzero x)
  have ha := (h.directional he).jumps_on_lines hd he
  rw [hs] at ha
  filter_upwards [ha] with z hz
  rw [← hz]
  apply local_jumps (h.domain.preimage (isometry_point he z).continuous)
  intro t ht
  exact (indicator_of_mem (show point e z t ∈ D from ht) u).symm

theorem Variation.matches (h : Variation D J u) (hq : ‖q‖ = 1) (μ : Measure (Body 2)) :
    sectionsMatch (transverse 2) D J u q μ :=
  Eventually.of_forall fun ξ => h.jumps_of_section (dir_unit hq ξ)

#print axioms restrict_test
#print axioms Variation.directional
#print axioms Variation.jumps_of_section
#print axioms Variation.matches

end NonLocalLib.Application.P18.ScalarSections
