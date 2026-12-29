module
public import NonLocalLib.Kernel.SlabProfiles
public import NonLocalLib.Application.P19Assemble
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Nonlocal energy bounds imply the exact basis-sum section hypotheses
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
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}
variable {T : TraceCarrier k U w}

open NonLocalLib.Application.P19Slicing
variable {q : Body d} {K a β M : ℝ} {W f : ℝ → ℝ} {δ : ℕ → ℝ}
  {z : ℕ → Body d → Body d}


theorem data_of_section (h : SectionVariation U (fun x => ⟪w x,e⟫) e) (hr : 0 < r) :
    RayData U w (r • e) e := by
  obtain ⟨G,hG,hh⟩ := h
  refine ⟨_,hG.const_mul r,?_⟩
  filter_upwards [hh] with z hz
  obtain ⟨S,f,g,hs,hv⟩ := hz
  rw [ray_preimage,ray_value]
  refine ⟨_,_,_,hs.scale hr,?_⟩
  rw [scale_variation hr hs.countable.measurableSet]
  exact mul_le_mul_of_nonneg_left hv hr.le

theorem data_of_slab (ho : IsOpen U) (hi : IntegrableOn w U) (hn : ξ ≠ 0)
    (hs : Sliced U w (direction q ξ)) :
    RayData U w ξ (unitRay ξ) := by
  have hh : direction q ξ = unitRay ξ := by rw [direction,ite_eq_right hn]
  rw [hh] at hs
  have hv : slabData U (fun x => ⟪w x,unitRay ξ⟫) (unitRay ξ) := hs
  have hl := hv.sections (normalized_norm hn) ho (Integrable.inner_const hi _)
  have hg := data_of_section hl (norm_pos_iff.mpr hn)
  rwa [show ‖ξ‖ • unitRay ξ = ξ from smul_inv_smul₀ (norm_ne_zero_iff.mpr hn) ξ] at hg

-- claim: P19-t6-4@2
/-- With positive radial mass and finite lower energy, the selected
basis satisfies the actual section hypothesis of Theorem 6.8. Both
the height of the slab representative and the non-unit ray parameter
are handled in the proof. -/
theorem nonlocal_sections [NeZero d] (hq : ‖q‖ = 1)
    (hK : 0 ≤ K) (hj : Measurable W) (hJ : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 β))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hu : MemLp w 2 (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t)
    (hrm : 0 < radialMass d W)
    (hL : liminf (fun n => (longitudinal hq).potential U (normalization d) W f (δ n) (z n)) atTop < ∞) :
    (∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M) ∧ IntegrableOn w U ∧
      ∃ B : Module.Basis (Fin d) ℝ (Body d), BasisData U w B := by
  obtain ⟨hwm,hbd⟩ := nonlocal_bd hq hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv hM hzM hp hrm hL
  obtain ⟨B,hB⟩ := controlled_basis hq hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv hM hzM hp hrm hL
  refine ⟨hwm,hbd.1,B,?_⟩
  intro i j _
  obtain ⟨hne,he⟩ := hB i j
  have hs := variation_from_cost (dir_unit hq _) hU hb.measure_lt_top hwm hM ha
    (extended hc hf ha hr ht).cap he
  exact data_of_slab hU hbd.1 hne hs

#print axioms data_of_section
#print axioms data_of_slab
#print axioms nonlocal_sections

end NonLocalLib.Application.P19.BoundedDeformation
