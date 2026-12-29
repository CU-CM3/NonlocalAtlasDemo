module
public import NonLocalLib.Kernel.ConvexVisible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A hole with interior cannot give an invisible slit
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open scoped Pointwise
open Module NonLocalLib.Kernel.Slicing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U D G : Set E} {x y : E} {s r B : ℝ}

theorem fullBase_no_ball (hx : fullBase U x) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ z : E, closedBall z (c*t) ⊆ closedBall x t \ U) :
    False := by
  let n := finrank ℝ E
  obtain ⟨t,hh,⟨z,hz⟩,ht⟩ :=
    ((hx (c^n/2) (by positivity)).and (h.and self_mem_nhdsWithin)).exists
  have ht' : 0 < t := ht
  have hi : U ∩ closedBall x t ∪ closedBall z (c*t) ⊆ closedBall x t :=
    union_subset inter_subset_right (hz.trans sdiff_subset)
  have hd : Disjoint (U ∩ closedBall x t) (closedBall z (c*t)) :=
    disjoint_left.mpr fun _ hu hy => (hz hy).2 hu.1
  have hm := measureReal_mono (μ := volume) hi measure_closedBall_lt_top.ne
  rw [measureReal_union hd measurableSet_closedBall
    (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_right))
    measure_closedBall_lt_top.ne] at hm
  have he : volume.real (closedBall z (c*t)) = c^n * volume.real (closedBall x t) := by
    rw [Measure.addHaar_real_closedBall volume z (mul_pos hc ht').le,
      Measure.addHaar_real_closedBall volume x ht'.le,mul_pow,mul_assoc]
  rw [he] at hm
  have hp : 0 < volume.real (closedBall x t) := by
    rw [Measure.addHaar_real_closedBall volume x ht'.le]
    exact mul_pos (pow_pos ht' _) (unit_ball_positive E)
  linarith [mul_pos (pow_pos hc n) hp]

theorem visible_remove (hu : includesDensityOne U)
    (hc : Convex ℝ D) (hx : closedBall x r ⊆ D) (hr : 0 < r) :
    includesDensityOne (U \ D) := by
  intro y hy
  have hU : fullBase U y := by
    intro η hη
    filter_upwards [hy η hη] with t ht
    exact ht.trans (measureReal_mono (inter_subset_inter sdiff_subset (Subset.refl _))
      (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_right)))
  refine ⟨hu _ hU,fun hD => ?_⟩
  let R := r+dist x y
  have hR : 0 < R := add_pos_of_pos_of_nonneg hr dist_nonneg
  refine fullBase_no_ball hy (div_pos hr hR) ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  have hs := div_pos ht.1 hR
  let s := t/R
  have hs' : s ≤ 1 := (div_le_one hR).mpr ht.2.le
  have hh := inner_ball_combo hc hx hs hs' hD
  have hl : (r/R)*t = s*r := by unfold s; ring
  rw [hl]
  refine ⟨s • x + (1-s) • y,?_⟩
  have he : dist (s • x + (1-s) • y) y = s * dist x y := by
    rw [dist_eq_norm,sub_smul,one_smul,show s • x + (y - s • y) - y = s • x - s • y by abel,
      ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hs,← dist_eq_norm]
  have hi : closedBall (s • x + (1-s) • y) (s*r) ⊆ closedBall y t := by
    apply closedBall_subset_closedBall'
    rw [he,← mul_add]
    exact (div_mul_cancel₀ t hR.ne').le
  exact fun z hz => ⟨hi hz,fun h => h.2 (hh hz)⟩

#print axioms fullBase_no_ball
#print axioms visible_remove

end NonLocalLib.Kernel.SliceLimit
