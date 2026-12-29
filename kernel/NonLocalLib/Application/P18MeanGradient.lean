module
public import NonLocalLib.Application.P18ResidualTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Identify the density by the mean Taylor remainder of equation (2.4)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ}

variable {p : Body 2} {r t : ℝ} {φ : Body 2 → ℝ}

theorem flat_remainder (s : Variation D J u) :
    ∀ᵐ x ∂volume.restrict D, negligibleVariation
      (linearError (D.indicator u) D x (innerSL ℝ (s.grad x))) x := by
  have hg := zeroDensity.oscillation (gradient_ext_int s)
  filter_upwards [ae_restrict_mem s.domain.measurableSet,ae_restrict_of_ae hg,
    ae_restrict_of_ae (jump_density_zero s)] with x hx h1 h2
  intro K hK
  obtain ⟨b,hb,hu⟩ := nhds_basis_closedBall.mem_iff.mp (s.domain.mem_nhds hx)
  obtain ⟨a,ha,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((h1 _ (half_pos hK)).and (h2 _ (half_pos hK)))
  let t := min (a/2) b
  have ht : 0 < t := lt_min (half_pos ha) hb
  have hta : t < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hu' : closedBall x t ⊆ D := (closedBall_subset_closedBall (min_le_right _ _)).trans hu
  exact ⟨t,ht,small_remainder s hx hu'
    (fun _ hr hr' => (hs ⟨hr,hr'.trans_lt hta⟩).1)
    (fun _ hr hr' => (hs ⟨hr,hr'.trans_lt hta⟩).2)⟩

def meanGradient (D : Set (Body 2)) (u : Body 2 → ℝ) (G : Body 2 → Body 2) :=
  ∀ᵐ x ∂volume.restrict D, Tendsto
    (fun r : ℝ => ⨍ y in ball x r, |u y - u x - ⟪y-x,G x⟫| / r) (𝓝[>] 0) (𝓝 0)

-- claim: P18-t3-1@2
/-- The weak density in the planar SBV representation satisfies the
specific averaged first-order criterion (2.4). The jump charge is
singular with respect to area. It does not enter this gradient. -/
theorem mean_gradient (s : Variation D J u) (hb : Bornology.IsBounded D) :
    meanGradient D u s.grad := by
  have hi := s.integrable.integrable_indicator s.domain.measurableSet
  filter_upwards [flat_remainder s,ae_restrict_mem s.domain.measurableSet,
    ae_restrict_of_ae (screenPoint.ae hi)] with x hx hD hm
  let L := innerSL ℝ (s.grad x)
  have he := hx.mean_limit (hi.sub (affine_integrable L x s.domain hb))
    (hm.subtract hi s.domain hb hD L)
  obtain ⟨b,hb',hs⟩ := nhds_basis_closedBall.mem_iff.mp (s.domain.mem_nhds hD)
  refine he.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb')] with r hr
  have hr' : ball x r ⊆ D := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (le_of_lt hr))).trans hs
  simp only [setAverage_eq]
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  simp only [linearError,indicator_of_mem (hr' hy),indicator_of_mem hD,
    sub_self,inner_zero_right,sub_zero,Real.norm_eq_abs,innerSL_apply_apply]
  rw [real_inner_comm,sub_right_comm]

#print axioms flat_remainder
#print axioms mean_gradient

end NonLocalLib.Application.P18.ScalarSections
