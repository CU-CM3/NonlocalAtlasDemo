module
public import NonLocalLib.Kernel.GoodBasis
public import NonLocalLib.Kernel.RadialNull
public import NonLocalLib.Kernel.BondCosine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A simultaneous set of good directions from a nonzero radial mass
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}

theorem pick_radius (hr : 0 < radialMass d W) (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t)
    {P : ℝ → Prop} (hm : ∀ᵐ t ∂volume, P t) :
    ∃ t ∈ Ioo (0:ℝ) 1, 0 < W t ∧ P t := by
  by_contra! h
  have he : (fun r => r^d * W r) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hm] with r ht hh
    have hw := (hp r ⟨ht.1.le,ht.2⟩).antisymm
      (le_of_not_gt fun hg => h r ht hg hh)
    simp [← hw]
  rw [radialMass,integral_congr_ae he,integral_zero] at hr
  exact hr.false

theorem direction_scale (q : Body d) {x : Body d} (hx : x ≠ 0) {a : ℝ} (ha : 0 < a) :
    direction q (a • x) = direction q x := by
  rw [direction,ite_eq_right (smul_ne_zero ha.ne' hx),norm_smul,Real.norm_of_nonneg ha.le,
    mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ ha.ne',mul_one,direction,ite_eq_right hx]

theorem transfer_rays [NeZero d] (q : Body d) (hC : 0 < C) (hj : Measurable W)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t) (hr : 0 < radialMass d W)
    {P : Body d → Prop} (hh : ∀ᵐ ξ ∂bondMeasure d C W, P (direction q ξ)) :
    ∀ᵐ ξ : Body d ∂volume, ξ ≠ 0 ∧ P (direction q ξ) := by
  rw [bondMeasure,ae_withDensity_iff (weight_meas C hj),ae_restrict_iff' measurableSet_ball] at hh
  have hn : ∀ᵐ x : Body d ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [ae_rescaling hh,hn] with x hx ht
  have h := norm_pos_iff.mpr ht
  have hg : Tendsto (fun t => ‖x‖⁻¹*t) (ae (volume : Measure ℝ)) (ae volume) :=
    (Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr h).ne').tendsto_ae
  obtain ⟨t,hu,hw,hs⟩ := pick_radius hr hp (hg.eventually hx)
  have ha := mul_pos (inv_pos.mpr h) hu.1
  have he : ‖(‖x‖⁻¹*t) • x‖ = t := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]; field_simp
  have hm : (‖x‖⁻¹*t) • x ∈ ball 0 1 := by rw [mem_ball,dist_zero_right,he]; exact hu.2
  have hw' : weight C W ((‖x‖⁻¹*t) • x) ≠ 0 := by
    rw [weight,he]; exact (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos hC hw) hu.1)).ne'
  exact ⟨ht,direction_scale q ht ha ▸ hs hm hw'⟩

theorem bond_basis [NeZero d] (q : Body d) (hC : 0 < C) (hj : Measurable W)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t) (hr : 0 < radialMass d W)
    {P : Body d → Prop} (hh : ∀ᵐ ξ ∂bondMeasure d C W, P (direction q ξ)) :
    ∃ B : Module.Basis (Fin d) ℝ (Body d),
      ∀ i j, B i + B j ≠ 0 ∧ P (direction q (B i+B j)) :=
  good_basis (transfer_rays q hC hj hp hr hh) (finrank_euclideanSpace_fin ..)

#print axioms pick_radius
#print axioms direction_scale
#print axioms transfer_rays
#print axioms bond_basis

end NonLocalLib.Kernel.Slicing
