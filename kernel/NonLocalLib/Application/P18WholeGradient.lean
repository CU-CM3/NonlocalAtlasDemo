module
public import NonLocalLib.Application.P18ZeroExtension
public import NonLocalLib.Kernel.LengthCalibration
public import NonLocalLib.Application.P18SectionsContact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Same gradient and same jumps in the whole-space convention of (2.3) and (2.4)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ}

open NonLocalLib.Application.P18.Sections
variable {z : SliceField D ℝ} {G : Body 2 → Body 2}

theorem whole_inside (ho : IsOpen D) (z : SliceField D ℝ) :
    ⇑(whole ho z) =ᵐ[volume.restrict D] (⇑z) :=
  (whole_eq ho z).restrict.trans (zero_inside ho z)

theorem cap_side (f : State) (x e : Body 2) (a : ℝ) :
    capTrace (⇑f) x e a ↔ side f x e a := by
  have he : capRegion x e = half x e := by
    funext r
    ext y
    simp only [capRegion,half,mem_inter_iff,mem_ofPred,real_inner_comm _ e]
  unfold capTrace side Sections.residual
  rw [he]
  have h : (fun r => (∫ y in half x e r, ‖f y - a‖) / volume.real (ball x r)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun r => (∫ y in half x e r, |f y - a|) / (Real.pi*r^2)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Real.norm_eq_abs,NonLocalLib.Application.P18.Sections.area x
      (show 0 < r from hr)]
  exact tendsto_congr' h

theorem whole_jumps (ho : IsOpen D) (z : SliceField D ℝ) :
    genuineJump D (⇑z) = {x ∈ D | jump (whole ho z) x} := by
  rw [← genuineJump_congr ho (whole_inside ho z)]
  ext x
  simp only [genuineJump,jump,mem_ofPred,cap_side]

theorem whole_first (ho : IsOpen D) (h : meanGradient D (⇑z) G) :
    ∀ᵐ x ∂volume.restrict D, firstOrder (whole ho z) x (G x) := by
  filter_upwards [h,ae_restrict_mem ho.measurableSet] with x hx hx'
  refine ⟨z x,hx.congr' ?_⟩
  obtain ⟨b,hb,hs⟩ := nhds_basis_ball.mem_iff.mp (ho.mem_nhds hx')
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with r hr hr'
  have hi := (ball_subset_ball (le_of_lt hr')).trans hs
  rw [setAverage_eq,smul_eq_mul,integral_div,inv_mul_eq_div,div_right_comm,
    NonLocalLib.Application.P18.Sections.area x (show 0 < r from hr),Sections.residual]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (whole_eq ho z),ae_restrict_mem measurableSet_ball] with y hy hy'
  rw [hy,zeroOutside,indicator_of_mem (hi hy'),affine,← sub_sub]

#print axioms whole_inside
#print axioms cap_side
#print axioms whole_jumps
#print axioms whole_first

end NonLocalLib.Application.P18.ScalarSections
