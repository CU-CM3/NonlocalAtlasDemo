module
public import NonLocalLib.Kernel.SmallPair
public import NonLocalLib.Kernel.BondRates
public import NonLocalLib.Application.P19SliceGradient
public import NonLocalLib.Kernel.SliceReadings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · From the intrinsic SBD derivative to prescribed finite differences
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Kernel.BondPassage
variable {ξ : Body d} {L : Body d → ℝ} {μ : Measure (Body d)}
    {φ : Body d → Body d} {df : ℝ → ℝ}

/-- The displacement stays fixed in this lemma. The translating radially scaled
step may be any prescribed positive null sequence. -/
theorem Deformation.sample (s : Deformation k U w) (hd : d = k+1) (hw : Measurable w)
    (he : ‖e‖ = 1) (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict U, Tendsto (fun n =>
      (⟪w (x + δ n • e),e⟫ - ⟪w x,e⟫) / δ n) atTop (𝓝 ⟪s.strain x e,e⟫) := by
  have hm (n : ℕ) : Measurable (fun x =>
      (⟪w (x + δ n • e),e⟫ - ⟪w x,e⟫) / δ n) := by fun_prop
  refine frame_limit he s.domain hm (s.vol_int e).aemeasurable ?_
  have hd' : finrank ℝ (Body d) = k + 1 := by simp [Body,hd]
  filter_upwards [slice_derivative s hd' he] with z hz
  have hv := sampled_derivative (fun t => ⟪w (point e z t),e⟫) hδ ht
  filter_upwards [hz,ae_restrict_of_ae hv] with t ht hv'
  simpa only [NonLocalLib.Kernel.Slicing.point,add_smul,← add_assoc] using hv' _ ht

theorem Deformation.bond_sample (s : Deformation k U w) (hd : d = k+1) (hw : Measurable w)
    (hq : ‖q‖ = 1) (hξ : ξ ≠ 0) (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict U, Tendsto (fun n =>
      NonLocalLib.Kernel.BondPassage.chord (longitudinal hq) (δ n) w (ξ,x))
        atTop (𝓝 ⟪s.strain x (direction q ξ),direction q ξ⟫) := by
  have hp : radius ξ • direction q ξ = ξ := by
    simp only [radius,direction,hξ,ite_false,smul_inv_smul₀ (norm_ne_zero_iff.mpr hξ)]
  have hl : Tendsto (fun n => δ n * radius ξ) atTop (𝓝 0) := by
    simpa using ht.mul_const (radius ξ)
  filter_upwards [s.sample hd hw (dir_unit hq ξ) (fun n => mul_pos (hδ n) (radius_pos ξ)) hl]
    with x hx
  simp only [mul_smul,hp] at hx
  exact hx

#print axioms Deformation.sample
#print axioms Deformation.bond_sample

end NonLocalLib.Application.P19.IntegralGeometry
