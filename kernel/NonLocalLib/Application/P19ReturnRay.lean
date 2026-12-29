module
public import NonLocalLib.Kernel.ScreenWork
public import NonLocalLib.Application.P19AllDirections
public import NonLocalLib.Application.P19FiniteMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Recover unit sections from the unnormalized directional hypothesis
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

/-- The section hypothesis before the conclusion supplies any common
bulk tensor or jump surface. S, f and g can be chosen line by line. -/
def RayData (U : Set (Body d)) (w : Body d → Body d) (ξ e : Body d) : Prop :=
  ∃ G : Screen e → ℝ, Integrable G volume ∧
    ∀ᵐ z : Screen e ∂volume, ∃ S f g,
      SpecialLine (rayDomain U ξ z) S (rayValue w ξ z) f g ∧ lineVariation S f g ≤ G z

theorem data_of_sections {k : ℕ} {h : Deformation k U w} (hs : Sections h ξ e r) :
    RayData U w ξ e := by
  refine ⟨_,hs.2.1,?_⟩
  filter_upwards [hs.1] with z hz
  exact ⟨_,_,_,hz,le_rfl⟩

theorem RayData.recover (h : RayData U w (r • e) e) (hr : 0 < r) :
    SectionVariation U (fun x => ⟪w x,e⟫) e := by
  obtain ⟨G,hG,hs⟩ := h
  refine ⟨_,hG.const_mul r⁻¹,?_⟩
  filter_upwards [hs] with z hz
  obtain ⟨S,f,g,hl,hv⟩ := hz
  have hi := inv_pos.mpr hr
  have h' := hl.scale hi
  rw [ray_preimage,ray_value] at h'
  have hd : stretchSet r⁻¹ (stretchSet r (chord U e z)) = chord U e z := by
    ext t
    simp only [stretchSet,mem_preimage,mul_inv_cancel_left₀ hr.ne']
  have hw : rescale r⁻¹ (rescale r (fun t => ⟪w (point e z t),e⟫)) =
      (fun x => ⟪w x,e⟫) ∘ point e z := by
    funext t
    simp only [rescale,Function.comp_apply,mul_inv_cancel_left₀ hr.ne',inv_mul_cancel_left₀ hr.ne']
  rw [hd,hw] at h'
  refine ⟨_,_,_,h',?_⟩
  rw [scale_variation hi hl.countable.measurableSet]
  exact mul_le_mul_of_nonneg_left hv hi.le

theorem diagonal_of_data (ho : IsOpen U) (hi : IntegrableOn w U) (hne : ξ ≠ 0)
    (hs : RayData U w ξ (‖ξ‖⁻¹ • ξ)) : Diagonal U w ξ := by
  let v := ‖ξ‖⁻¹ • ξ
  have hv : ‖v‖ = 1 := normalized_norm hne
  have hr := norm_pos_iff.mpr hne
  have he : ‖ξ‖ • v = ξ := smul_inv_smul₀ hr.ne' ξ
  have hs' : RayData U w (‖ξ‖ • v) v := he.symm ▸ hs
  obtain ⟨C,hc⟩ := (hs'.recover hr).work hv ho (Integrable.inner_const hi v)
  refine ⟨‖ξ‖ * ‖ξ‖ * C,fun φ h => ?_⟩
  have hx := smul_work (U:=U) (w:=w) φ v v ‖ξ‖ ‖ξ‖
  rw [he] at hx
  rw [hx,abs_mul,abs_of_nonneg (mul_self_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hc φ h.1 h.2.1 h.2.2.1 h.2.2.2) (mul_self_nonneg _)

#print axioms data_of_sections
#print axioms RayData.recover
#print axioms diagonal_of_data

end NonLocalLib.Application.P19.BoundedDeformation
