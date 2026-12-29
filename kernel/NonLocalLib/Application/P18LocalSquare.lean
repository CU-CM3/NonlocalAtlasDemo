module
public import NonLocalLib.Kernel.JumpRestriction
public import NonLocalLib.Kernel.LocalSquare
public import NonLocalLib.Application.P18AngularReconstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Restriction to the body and the boundary jump charge
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {U O A : Set (Body 2)} {w : Body 2 → ℝ} {q e : Body 2}
    {J f : ℝ → ℝ} {a b K C M B ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.BondPassage
variable {p : ℝ → ℝ}

theorem Variation.localize (s : Variation O (genuineJump O w) w)
    (hU : IsOpen U) (hi : U ⊆ O) :
    ∃ t : Variation U (genuineJump U w) w, t.grad = s.grad ∧
      t.normal = s.normal ∧ t.amplitude = s.amplitude := by
  rw [restrict_genuine_jump w hi]
  refine ⟨⟨hU,s.integrable.mono_set hi,s.grad,s.density.mono_set hi,s.normal,s.amplitude,
    inter_subset_left,s.cover.restrict inter_subset_right
      (hU.measurableSet.inter s.cover.borel),s.measurable,
    fun x hx => s.nonzero x hx.2,s.finite.mono_set inter_subset_right,?_⟩,rfl,rfl,rfl⟩
  intro e he φ hφ hc ht
  have hz (x) (hx : x ∉ U) : φ x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (ht h))
  have hf (x) (hx : x ∉ U) : fderiv ℝ φ x e = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport φ from fun h => hx (ht h))]
    rfl
  have hv (F : Body 2 → ℝ) (hF : ∀ x ∉ U, F x = 0) :
      (∫ x in U, F x) = ∫ x in O, F x := by
    simpa only [inter_eq_self_of_subset_left hi] using test_intersection volume hU hF O
  rw [hv _ (fun x hx => by rw [hf x hx,mul_zero]),
    hv (fun x => ⟪s.grad x,e⟫ * φ x) (fun x hx => by rw [hz x hx,mul_zero]),
    test_intersection _ hU (f := fun x => s.amplitude x * ⟪s.normal x,e⟫ * φ x)
      (fun x hx => by rw [hz x hx,mul_zero])]
  exact s.weak e he φ hφ hc (ht.trans hi)

theorem Variation.zero_bulk (s : Variation O A w)
    (he : ‖e‖ = 1) (hU : IsOpen U) (hi : U ⊆ O)
    (hz : ∀ x ∉ U, w x = 0) :
    bulkMass O (fun x => ⟪s.grad x,e⟫) = bulkMass U (fun x => ⟪s.grad x,e⟫) := by
  refine local_square he hU s.domain hi hz (Integrable.inner_const s.density e) ?_
  have hd : finrank ℝ (Body 2) = 1 + 1 := finrank_euclideanSpace_fin ..
  filter_upwards [(s.directional he).interior_gradient hd he] with z hz
  filter_upwards [hz,ae_restrict_mem (s.domain.preimage
    (isometry_point he z).continuous).measurableSet] with t ht ha
  rw [indicator_of_mem (show NonLocalLib.Kernel.Slicing.point e z t ∈ O from ha)] at ht
  exact ht

#print axioms Variation.localize
#print axioms Variation.zero_bulk

end NonLocalLib.Application.P18.ScalarSections
