module

public import NonLocalLib.Application.H3MatrixSets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Regular variation for moving real ratios

Use a common point in two large sets of multipliers. This controls
noncommuting matrix quotients at two arbitrary diverging sequences
with a positive limiting ratio.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Matrix

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Application.H3Fifth Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {u v : ℕ → ℝ}
    {a b r d ε : ℝ}

theorem chain (B : ℝ → E ≃L[ℝ] E) {x y : ℝ} (hy : 0 < y) (t : ℝ) :
    (ray B x t).comp (quotient B x y) = ray B y (x/y*t) := by
  ext w
  have he : x/y*t*y = t*x := by
    rw [mul_right_comm,div_mul_cancel₀ _ hy.ne',mul_comm]
  change B (t*x) ((B x).symm (B x ((B y).symm w))) =
    B (x/y*t*y) ((B y).symm w)
  rw [ContinuousLinearEquiv.symm_apply_apply,he]

theorem Varying.localize (h : Varying B K) (ha : 0 < a) (he : 0 < ε) :
    ∃ d ∈ Ioc (0:ℝ) 1, ∀ r, dist r a < d → ∀ t ∈ Icc (1:ℝ) (1+d),
      r*t ∈ Icc (a/2) (2*a) ∧ ‖K (r*t)-K a‖ < ε ∧ ‖K t-K 1‖ < ε := by
  let f (p : ℝ × ℝ) := p.1*p.2
  have hf : Tendsto f (𝓝 (a,(1:ℝ))) (𝓝 a) := by
    simpa [f] using (show Continuous f by unfold f; fun_prop).tendsto (a,(1:ℝ))
  have h₁ := hf.eventually (Ioo_mem_nhds (half_lt_self ha) (by linarith : a < 2*a))
  have h₂ := ((h.cont a ha).tendsto.comp hf).eventually (Metric.ball_mem_nhds _ he)
  have h₃ := ((h.cont 1 one_pos).tendsto.comp
    (continuous_snd.tendsto (a,(1:ℝ)))).eventually (Metric.ball_mem_nhds _ he)
  obtain ⟨q,hq,hq'⟩ := Metric.eventually_nhds_iff.mp (h₁.and (h₂.and h₃))
  let d := min (q/2) 1
  refine ⟨d,⟨by unfold d; positivity,min_le_right _ _⟩,?_⟩
  intro r hr t ht
  have hd : d < q := (min_le_left _ _).trans_lt (half_lt_self hq)
  have h₄ : dist (r,t) (a,(1:ℝ)) < q := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq t,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact ⟨hr.trans hd,by linarith [ht.2]⟩
  obtain ⟨h₅,h₆,h₇⟩ := hq' h₄
  exact ⟨⟨h₅.1.le,h₅.2.le⟩,by rw [← dist_eq_norm]; exact h₆,
    by rw [← dist_eq_norm]; exact h₇⟩

theorem Varying.transfer [SecondCountableTopology (E →L[ℝ] E)] (h : Varying B K)
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (ha : 0 < a) (hr : Tendsto (fun n => u n/v n) atTop (𝓝 a)) :
    Tendsto (fun n => quotient B (u n) (v n)) atTop (𝓝 (K a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let D := ‖K a‖
  have hD : 0 < D+1 := by unfold D; positivity
  let b := min (1/4) (ε/8/(D+1))
  have hb : 0 < b := by unfold b; positivity
  have h₁ : b*(D+1) ≤ ε/8 := (le_div_iff₀ hD).mp (min_le_right _ _)
  obtain ⟨d,hd,hd'⟩ := h.localize ha hb
  have hp := hd.1
  obtain ⟨S,hS,hS'⟩ := h.uniform hu (show 0 < d/4 by positivity) hb one_pos 2
  obtain ⟨U,hU,hU'⟩ := h.uniform hv (show 0 < a*d/8 by positivity) hb (half_pos ha) (2*a)
  filter_upwards [hS',hU',hv.eventually (eventually_gt_atTop 0),
    hr.eventually (lt_mem_nhds (half_lt_self ha)),hr.eventually (Metric.ball_mem_nhds _ hp)]
      with n hs hv hy hq hq'
  obtain ⟨t,ht,hs',hv'⟩ := common hp ha hS hU hq.le
  obtain ⟨hm,hv₁,hs₁⟩ := hd' _ hq' t ht
  rw [h.one] at hs₁
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (absorption hb (min_le_left _ _) (le_refl ‖K a‖)
    (T := ray B (u n) t) ?_ ?_) (by change 4*b*(D+1) < ε; nlinarith)
  · have hs₂ := hs t ⟨ht.1,by linarith [ht.2,hd.2]⟩ hs'
    exact (norm_sub_le_norm_sub_add_norm_sub _ (K t) _).trans (by linarith)
  rw [chain B hy]
  have hv₂ := hv _ hm hv'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (K (u n/v n*t)) _).trans (by linarith)

#print axioms Varying.transfer

end NonLocalLib.Application.H3.Matrix
