module
public import NonLocalLib.Application.P19Tensor
public import NonLocalLib.Kernel.SectionLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The disintegration formula holds on all Borel sets
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}

abbrev SectionsFor (U : Set (Body d)) (w : Body d → Body d) (e : Body d) :=
  SectionField U (fun x => ⟪w x,e⟫) e

theorem BD.disintegrate (h : BD U w) (ho : IsOpen U) (he : ‖e‖ = 1)
    (F : SectionsFor U w e) {A : Set (Body d)} (hA : MeasurableSet A) :
    Integrable (fun z => F.reading z (window U A)) volume ∧
    h.entry e e A = ∫ z, F.reading z (window U A) := by
  obtain ⟨L,hL,hw,hm⟩ := (h.acts e e).borel
  rw [← hm A hA]
  apply F.localize he ho (Integrable.inner_const h.1 e) hL _ hA
  intro φ hd hc ht
  rw [hw φ ⟨hd,hc,ht⟩,component,work]
  ring

theorem RayData.fields (h : RayData U w ξ (‖ξ‖⁻¹ • ξ)) (hn : ξ ≠ 0) :
    Nonempty (SectionsFor U w (‖ξ‖⁻¹ • ξ)) := by
  have hr := norm_pos_iff.mpr hn
  have he : ‖ξ‖ • (‖ξ‖⁻¹ • ξ) = ξ := smul_inv_smul₀ hr.ne' ξ
  have hs : RayData U w (‖ξ‖ • (‖ξ‖⁻¹ • ξ)) (‖ξ‖⁻¹ • ξ) := by rw [he]; exact h
  exact (hs.recover hr).fields

-- claim: P19-t6-8@1
/-- For the actual reverse section data, the projected distribution
is recovered on every Borel set, including volume-null sets. Each
normalized projection has the factor ‖ξ‖² on return to ξ. -/
theorem basis_disintegrate (ho : IsOpen U) (hi : IntegrableOn w U)
    (B : Module.Basis (Fin d) ℝ (Body d)) (h : BasisData U w B)
    (i j : Fin d) (hn : B i + B j ≠ 0) :
    ∃ F : SectionsFor U w (‖B i + B j‖⁻¹ • (B i + B j)),
      ∀ A, MeasurableSet A →
        Integrable (fun z => F.reading z (window U A)) volume ∧
        (bd_of_basis ho hi B h).entry (B i+B j) (B i+B j) A =
          ‖B i+B j‖^2 * ∫ z, F.reading z (window U A) := by
  let ξ := B i+B j
  let v := ‖ξ‖⁻¹ • ξ
  let b := bd_of_basis ho hi B h
  obtain ⟨F⟩ := (h i j hn).fields hn
  refine ⟨F,fun A hA => ?_⟩
  obtain ⟨hf,hg⟩ := b.disintegrate ho (normalized_norm hn) F hA
  have he : ‖ξ‖ • v = ξ := smul_inv_smul₀ (norm_ne_zero_iff.mpr hn) ξ
  refine ⟨hf,?_⟩
  change b.entry ξ ξ A = ‖ξ‖^2 * _
  rw [← hg]
  change b.entry ξ ξ A = ‖ξ‖^2 * b.entry v v A
  calc
    _ = b.entry (‖ξ‖ • v) (‖ξ‖ • v) A := by rw [he]
    _ = _ := by
      rw [b.scale_entry ho _ _ _ hA,b.symm ho v,b.scale_entry ho _ _ _ hA]
      ring

#print axioms BD.disintegrate
#print axioms RayData.fields
#print axioms basis_disintegrate

end NonLocalLib.Application.P19.BoundedDeformation
