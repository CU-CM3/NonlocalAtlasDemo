module
public import NonLocalLib.Kernel.ProbeGradient
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import NonLocalLib.Kernel.SliceField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform approximation of space-time slices in L²
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.TimeProbes
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {d : ℕ} {U : Set (Body d)} {T : ℝ}
variable {E : Type*} [NormedAddCommGroup E]
variable {F G : ℝ × Body d → E}
  {V W : ℝ → SliceField U E}

def sectionAt (F : ℝ × Body d → E) (t : ℝ) (x : Body d) := F (t,x)

theorem close_slices [IsFiniteMeasure (volume.restrict U)] (η : ℝ) (hη : 0 < η) :
    ∃ c > (0:ℝ), ∀ u v : SliceField U E, (∀ᵐ x ∂volume.restrict U, ‖u x-v x‖ ≤ c) →
      dist u v < η := by
  let D := Lp.const 2 (volume.restrict U) (1:ℝ)
  let c := η/(‖D‖+1)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,fun u v h => ?_⟩
  rw [dist_eq_norm]
  have hh : c*‖D‖ < η := by
    unfold c
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  refine lt_of_le_of_lt (Lp.norm_le_mul_norm_of_ae_le_mul ?_) hh
  filter_upwards [Lp.coeFn_sub u v,Lp.coeFn_const 2 (volume.restrict U) (1:ℝ),h] with x hx hd ha
  change D x = 1 at hd
  rw [hx,hd,Pi.sub_apply,norm_one,mul_one]
  exact ha

theorem slice_cont [IsFiniteMeasure (volume.restrict U)]
    (hV : ∀ t, ⇑(V t) =ᵐ[volume.restrict U] sectionAt F t)
    (hu : UniformContinuous F) : Continuous V := by
  refine continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr ?_
  intro η hη
  obtain ⟨c,hc,h⟩ := close_slices (E := E) (U := U) η hη
  obtain ⟨r,hr,h'⟩ := Metric.uniformContinuous_iff.mp hu c hc
  filter_upwards [Metric.ball_mem_nhds t hr] with s hs
  apply h
  filter_upwards [hV t,hV s] with x hx hy
  rw [hx,hy,← dist_eq_norm]
  exact (h' (show dist (s,x) (t,x) < r by rwa [dist_prod_same_right])).le

theorem slope_realized {f g : ℝ → ℝ} (hg : ∀ s, HasDerivAt f (g s) s)
    {t s : ℝ} (hne : s ≠ t) :
    ∃ c : ℝ, dist c t ≤ dist s t ∧ slope f t s = g c := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun r => (hg r).continuousAt
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨c,⟨ha,hb⟩,h'⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn fun r _ => hg r
    refine ⟨c,?_,by rw [slope_comm,slope_def_field,h']⟩
    rw [Real.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr hb),abs_of_neg (sub_neg.mpr h)]
    linarith
  obtain ⟨c,⟨ha,hb⟩,h'⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn fun r _ => hg r
  refine ⟨c,?_,by rw [slope_def_field,h']⟩
  rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr ha),abs_of_pos (sub_pos.mpr h)]
  linarith

/-- The scalar mean value theorem applied to the projection onto the
actual vector error gives a norm estimate, without claiming an exact
vector-valued mean value identity. -/
theorem slope_by_projection [InnerProductSpace ℝ E] {f g : ℝ → E}
    (hg : ∀ r, HasDerivAt f (g r) r) {s t : ℝ} (hne : s ≠ t) :
    ∃ c : ℝ, dist c t ≤ dist s t ∧ ‖slope f t s-g t‖ ≤ ‖g c-g t‖ := by
  let e := slope f t s-g t
  have h (r : ℝ) : HasDerivAt (fun a => ⟪f a,e⟫) ⟪g r,e⟫ r := by
    simpa only [inner_zero_right,zero_add] using (hg r).inner ℝ (hasDerivAt_const r e)
  obtain ⟨c,hc,h'⟩ := slope_realized h hne
  refine ⟨c,hc,?_⟩
  have he : ⟪slope f t s,e⟫ = ⟪g c,e⟫ := by
    rw [← h',slope_def_module,slope_def_module,real_inner_smul_left,inner_sub_left]
    rfl
  have hq : ‖e‖^2 ≤ ‖g c-g t‖ * ‖e‖ := by
    rw [← real_inner_self_eq_norm_sq]
    suffices h : ⟪e,e⟫ = ⟪g c-g t,e⟫ by rw [h]; exact real_inner_le_norm _ _
    exact (inner_sub_left _ _ _).trans (by rw [he,inner_sub_left])
  change ‖e‖ ≤ _
  rcases (norm_nonneg e).eq_or_lt with h₀|h₀
  · exact h₀.ge.trans (norm_nonneg _)
  rw [sq] at hq
  exact le_of_mul_le_mul_right hq h₀

#print axioms slope_by_projection
#print axioms close_slices
#print axioms slice_cont
#print axioms slope_realized

end NonLocalLib.Kernel.TimeProbes
