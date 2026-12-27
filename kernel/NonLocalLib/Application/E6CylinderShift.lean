module

public import NonLocalLib.Application.E6CylinderProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time differences fall on the test function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {h B : ℝ}
    {p q u : ℝ → Y} {v : ℕ → ℝ → Y} {d : ℕ → ℝ}

def forward (p : ℝ → Y) (h t : ℝ) := h⁻¹ • (p (t+h)-p t)

theorem shift (hu : StronglyMeasurable u) (hb : ∀ t, ‖u t‖ ≤ B)
    (hp : Continuous p) (hk : HasCompactSupport p) (h : ℝ) :
    (∫ t, ⟪u t,forward p h t⟫) = (∫ t, h⁻¹ * ⟪u (t-h)-u t,p t⟫) := by
  have aux (w : ℝ → Y) (hw : StronglyMeasurable w) (hc : ∀ t, ‖w t‖ ≤ B) :
      Integrable (fun t => ⟪w t,p t⟫) := by
    apply ((hp.integrable_of_hasCompactSupport hk).norm.const_mul B).mono'
      (hw.aestronglyMeasurable.inner hp.aestronglyMeasurable)
    exact Eventually.of_forall fun t => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hc t) (norm_nonneg _))
  have h₁ := aux u hu hb
  have h₂ := aux (fun t => u (t-h))
    (hu.comp_measurable (measurable_id.sub_const h)) (fun _ => hb _)
  have h₃ := h₂.comp_add_right h
  simp only [add_sub_cancel_right] at h₃
  simp only [forward,real_inner_smul_right,inner_sub_right,inner_sub_left,
    integral_const_mul,integral_sub h₃ h₁,integral_sub h₂ h₁]
  have he := integral_add_right_eq_self (μ := volume) (fun t => ⟪u (t-h),p t⟫) h
  simp only [add_sub_cancel_right] at he
  rw [he]

theorem quotient_bound (hh : 0 < h) (hp : ∀ t, HasDerivAt p (q t) t)
    (hb : ∀ t, ‖q t‖ ≤ B) (t : ℝ) : ‖forward p h t‖ ≤ B := by
  have he := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hp t).hasDerivWithinAt) (fun t _ => hb t)
    (mem_univ t) (mem_univ (t+h))
  rw [add_sub_cancel_left,Real.norm_of_nonneg hh.le] at he
  rw [forward,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hh).le,inv_mul_le_iff₀ hh,mul_comm h]
  exact he

theorem test_limit (hm : ∀ n, StronglyMeasurable (v n)) (hb : ∀ n t, ‖v n t‖ ≤ B)
    (hu : ∀ t, Tendsto (fun n => v n t) atTop (𝓝 (u t)))
    (hd : ∀ n, 0 < d n) (hz : Tendsto d atTop (𝓝 0))
    (hp : ∀ t, HasDerivAt p (q t) t) (hq : Continuous q) (hk : HasCompactSupport p) :
    Tendsto (fun n => ∫ t, (d n)⁻¹ * ⟪v n (t-d n)-v n t,p t⟫) atTop
      (𝓝 (∫ t, ⟪u t,q t⟫)) := by
  have hcont : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have hq' : HasCompactSupport q := (show q = deriv p from funext fun t => (hp t).deriv.symm) ▸
    hk.deriv
  obtain ⟨C,hC⟩ := hq'.exists_bound_of_continuous hq
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0:ℝ)
  let K := closedBall (0:ℝ) (R+1)
  simp_rw [← shift (hm _) (hb _) hcont hk]
  refine tendsto_integral_filter_of_dominated_convergence
    (K.indicator (fun _ => B*C)) ?_ ?_
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)) ?_
  · filter_upwards with n
    exact (hm n).aestronglyMeasurable.inner (show Continuous (forward p (d n))
      from (hcont.comp (continuous_id.add continuous_const) |>.sub hcont).const_smul _).aestronglyMeasurable
  · filter_upwards [hz.eventually (gt_mem_nhds one_pos)] with n hn
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ K
    · rw [indicator_of_mem ht]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (hb n t)
        (quotient_bound (hd n) hp hC t) (norm_nonneg _)
        ((norm_nonneg _).trans (hb n t)))
    have ha : t ∉ tsupport p := fun h => ht (closedBall_subset_closedBall
      (show R ≤ R+1 from le_add_of_nonneg_right zero_le_one) (hR h))
    have ha' : t+d n ∉ tsupport p := by
      intro h
      have h₁ := hR h
      apply ht
      rw [mem_closedBall,dist_zero_right] at h₁ ⊢
      have h₂ := norm_sub_le (t+d n) (d n)
      rw [add_sub_cancel_right,Real.norm_of_nonneg (hd n).le] at h₂
      exact h₂.trans (add_le_add h₁ hn.le)
    simp [indicator_of_notMem ht,forward,image_eq_zero_of_notMem_tsupport ha,
      image_eq_zero_of_notMem_tsupport ha']
  · have he : Tendsto d atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall fun n => (hd n).ne'⟩
    exact Eventually.of_forall fun t => (hu t).inner ((hp t).tendsto_slope_zero.comp he)

end NonLocalLib.Application.E6Cylinder
