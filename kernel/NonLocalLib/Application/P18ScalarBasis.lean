module
public import NonLocalLib.Application.P18FromAxes
public import NonLocalLib.Kernel.ScalarMultiple
public import NonLocalLib.Application.P19NonlocalData
public import NonLocalLib.Application.P18GradientBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Select a common basis directly from the scalar bond budget
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19.IntegralGeometry
open NonLocalLib.Application.P19.BoundedDeformation
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x n : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ} {c : ℝ≥0∞}

variable {B : Basis (Fin 2) ℝ (Body 2)}

open NonLocalLib.Application.P19Slicing
variable {ξ : Body 2}
def LineCost (U : Set (Body 2)) (u : Body 2 → ℝ) (a β : ℝ) (e : Body 2) : Prop :=
  ∃ H : Body 2 → ℝ≥0∞, Measurable H ∧ (∫⁻ y in slab e, H y) < ∞ ∧
    ∀ᵐ y ∂volume.restrict (slab e),
      let D := (fun t : ℝ => y+t•e) ⁻¹' U
      let g := fun t : ℝ => u (y+t•e)
      (FiniteSBV D g ∧ MemLp g ∞ (volume.restrict D)) ∧ griffith D a β g ≤ H y


theorem cost_section (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hi : IntegrableOn u U) (hM : 0 ≤ M) (hu : ∀ᵐ x ∂volume.restrict U, ‖u x‖ ≤ M)
    (ha : 0 < a) (hβ : 0 < β) (he : ‖e‖ = 1)
    (hs : LineCost U u a β e) : SectionVariation U u e := by
  have hh : ∀ x, ⟪u x • e,e⟫ = u x := by
    intro x
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,show ‖e‖ = 1 from he,one_pow,mul_one]
  have hc : Controlled U (fun x => u x • e) a β e := by
    simpa only [Controlled,LineCost,hh] using (show LineCost U u a β e from hs)
  have hm : ∀ᵐ x ∂volume.restrict U, ‖u x • e‖ ≤ M :=
    hu.mono fun x hx => by rwa [norm_smul,show ‖e‖ = 1 from he,mul_one]
  have hv : slabData U (fun x => ⟪u x • e,e⟫) e :=
    variation_from_cost (w := fun y => u y • e) he ho hb.measure_lt_top hm hM ha hβ hc
  simp only [hh] at hv
  exact hv.sections he ho hi

theorem duplicate_sections (h : SectionVariation U u e) :
    SectionVariation U (fun x => ⟪duplicate (u x),e⟫) e := by
  change SectionVariation U (fun x => ⟪u x • ∑ i, axes 2 i,e⟫) e
  simp only [real_inner_smul_left]
  exact h.multiple ⟪∑ i, axes 2 i,e⟫

theorem ray_cost (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hi : IntegrableOn u U) (hM : 0 ≤ M) (hu : ∀ᵐ x ∂volume.restrict U, ‖u x‖ ≤ M)
    (ha : 0 < a) (hβ : 0 < β) (hne : ξ ≠ 0)
    (hs : LineCost U u a β (direction q ξ)) :
    RayData U (fun x => duplicate (u x)) ξ (unitRay ξ) := by
  have hh : direction q ξ = unitRay ξ := by rw [direction,ite_eq_right hne]
  rw [hh] at hs
  have h := duplicate_sections (cost_section ho hb hi hM hu ha hβ (normalized_norm hne) hs)
  have hg := data_of_section (w := fun y => duplicate (u y)) h (norm_pos_iff.mpr hne)
  rwa [show ‖ξ‖ • unitRay ξ = ξ from smul_inv_smul₀ (norm_ne_zero_iff.mpr hne) ξ] at hg

#print axioms cost_section
#print axioms duplicate_sections
#print axioms ray_cost

end NonLocalLib.Application.P18.ScalarSections
