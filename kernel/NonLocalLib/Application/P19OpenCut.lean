module
public import NonLocalLib.Kernel.JumpRestriction
public import NonLocalLib.Application.P19LEFM
public import NonLocalLib.Application.P19TraceBall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Localizing a deformation without creating a jump on the cut
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
variable {x u₀ v₀ : SliceField U (Body d)}

theorem jumpSet_inside (w : Body d → Body d) (hi : U ⊆ O) :
    jumpSet U w = U ∩ jumpSet O w := by
  ext x
  exact ⟨fun h => ⟨h.1,hi h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem Deformation.localize (s : Deformation k O w) (hU : IsOpen U) (hi : U ⊆ O) :
    ∃ t : Deformation k U w, t.strain = s.strain := by
  refine ⟨⟨hU,s.integrable.mono_set hi,s.strain,s.density.mono_set hi,U ∩ s.carrier,
    s.normal,s.jump,inter_subset_left,s.cover.restrict inter_subset_right
      (hU.measurableSet.inter s.cover.borel),?_,s.measurable,
    fun x hx => s.traces x hx.2,s.finite.mono_set inter_subset_right,?_⟩,rfl⟩
  · rw [jumpSet_inside w hi]
    filter_upwards [s.represents] with x hx
    exact and_congr_right fun _ => hx
  intro e he φ hφ hc ht
  have hz (x) (hx : x ∉ U) : φ x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (ht h))
  have hf (x) (hx : x ∉ U) : fderiv ℝ φ x e = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport φ from fun h => hx (ht h))]
    rfl
  have hv (F : Body d → ℝ) (hF : ∀ x ∉ U, F x = 0) :
      (∫ x in U, F x) = ∫ x in O, F x := by
    simpa only [inter_eq_self_of_subset_left hi] using test_intersection volume hU hF O
  rw [hv _ (fun x hx => by rw [hf x hx,mul_zero]),
    hv (fun x => ⟪s.strain x e,e⟫ * φ x) (fun x hx => by rw [hz x hx,mul_zero]),
    test_intersection _ hU (f := fun x => ⟪s.jump x,e⟫ * ⟪s.normal x,e⟫ * φ x)
      (fun x hx => by rw [hz x hx,mul_zero])]
  exact s.weak e he φ hφ hc (ht.trans hi)

#print axioms jumpSet_inside
#print axioms Deformation.localize

end NonLocalLib.Application.P19.IntegralGeometry
