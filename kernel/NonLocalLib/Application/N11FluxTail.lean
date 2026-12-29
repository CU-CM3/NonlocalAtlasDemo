module
public import NonLocalLib.Application.N11FluxSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · Absolute integrability and zero contribution at infinity
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Normal
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing
open scoped ContDiff
variable {d : ℕ} {x y : Space d} {t : ℝ}

variable [NeZero d] {e : Space d}

theorem regular_zero (he : ‖e‖ = 1) (ht : 0 < t) (b : ContDiffBump x) :
    Tendsto (regular e t b) (cocompact _) (𝓝 0) := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  have hl := tendsto_dist_left_cocompact_atTop x
  have ht' := (tendsto_rpow_neg_atTop (by linarith : 0 < (d:ℝ)+t-1)).comp hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ ht'
  filter_upwards [hl.eventually (eventually_gt_atTop b.rOut)] with y hy
  have hn : 0 < ‖x-y‖ := by rw [← dist_eq_norm]; exact b.rOut_pos.trans hy
  change ‖regular e t b y‖ ≤ (dist x y) ^ (-((d:ℝ)+t-1))
  rw [regular_outside _ _ _ (by rw [dist_comm]; exact hy.le),bare,radial,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (Real.rpow_nonneg hn.le _),dist_eq_norm]
  have h := abs_real_inner_le_norm e (x-y)
  rw [he,one_mul] at h
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn.le _)).trans_eq ?_
  rw [show -((d:ℝ)+t-1) = 1+ -((d:ℝ)+t) by ring,Real.rpow_add hn,Real.rpow_one]

theorem slope_integrable (he : ‖e‖ = 1) (ht : 0 < t) (h₂ : t < 2)
    (b : ContDiffBump x) : Integrable (slope e t b) volume := by
  let K := closedBall x (max 1 b.rOut)
  have hc : IsCompact K := isCompact_closedBall _ _
  have hi := (slope_cont e t b).continuousOn.integrableOn_compact (μ:=volume) hc
  have hg := ((template_integrable (d:=d) (q:=2) ⟨ht,Or.inr ⟨rfl,h₂⟩⟩).comp_sub_left x).const_mul
    (1+((d:ℝ)+t))
  have ho : IntegrableOn (slope e t b) Kᶜ volume := by
    refine (hg.integrableOn (s:=Kᶜ)).mono' (slope_cont e t b).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hc.measurableSet.compl] with y hy
    have hh := lt_of_not_ge (show ¬dist y x ≤ max 1 b.rOut from hy)
    have h₁ : 1 < ‖x-y‖ := by rw [← dist_eq_norm,dist_comm]; exact lt_of_le_of_lt (le_max_left ..) hh
    rw [explicit he t b ((le_max_right ..).trans_lt hh),Real.norm_eq_abs,abs_mul,radial,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply (mul_le_mul_of_nonneg_right (factor_bound he ht x y)
      (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq
    simp only [template,profile,ite_eq_right (not_le.mpr h₁),mul_one,
      NonLocalLib.Kernel.Fractional.weight,finrank_euclideanSpace_fin,neg_add_rev]
    ring_nf
  have ha := hi.union ho
  rwa [union_compl_self,integrableOn_univ] at ha

#print axioms regular_zero
#print axioms slope_integrable

end NonLocalLib.Application.N11.Critical.Normal
