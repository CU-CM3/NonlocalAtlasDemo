module

public import NonLocalLib.Application.E6ContinuePrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Inverting the signed power at zeros

Away from zero, ordinary differentiation gives the inverse chain rule.
At a cutoff endpoint the truncated inverse has a local extremum. Its
derivative is then zero whenever it exists, and Lean's derivative
convention also gives zero at points of nondifferentiability. Each
truncated inverse is absolutely continuous. Dominated convergence
therefore recovers the full integral formula even across zero sets.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Dissipation

variable {p u v t a b : ℝ} {z w : ℝ → ℝ}

/-- The candidate is set to zero on the zero set. No differentiability
at an individual zero of the signed power is assumed. -/
def rate (p u v : ℝ) : ℝ := if u = 0 then 0 else v*p*|u|^(p-1)

theorem outside (hp : 0 < p) (hd : HasDerivAt z v t) (hz : z t ≠ 0) :
    HasDerivAt (fun s => pressure p (z s)) (rate p (z t) v) t := by
  rw [rate,ite_eq_right hz]
  rcases hz.lt_or_gt with h|h
  · have h₁ := ((hd.neg.rpow_const (p := p) (Or.inl (neg_ne_zero.mpr hz))).neg)
    simp only [Pi.neg_apply,neg_mul,neg_neg] at h₁
    rw [abs_of_neg h]
    apply h₁.congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with s hs
    exact neg_pressure hp (le_of_lt hs)
  rw [abs_of_pos h]
  apply (hd.rpow_const (p := p) (Or.inl hz)).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with s hs
  exact pos_pressure hp (le_of_lt hs)

theorem trim_rate (hp : 0 < p) (hd : HasDerivAt z v t) (n : ℕ) :
    deriv (trim p n ∘ z) t = if ε n < |z t| then rate p (z t) v else 0 := by
  have hp₀ := ε_pos n
  split_ifs with h
  · have hz : z t ≠ 0 := abs_pos.mp (hp₀.trans h)
    rcases hz.lt_or_gt with hu|hu
    · have h' : ε n < -z t := by rwa [abs_of_neg hu] at h
      apply HasDerivAt.deriv
      apply ((outside hp hd hz).const_add ((ε n)^p)).congr_of_eventuallyEq
      filter_upwards [hd.continuousAt.neg.eventually (lt_mem_nhds h')] with s hs
      change ε n < -z s at hs
      have hs' : z s ≤ 0 := neg_nonneg.mp (hp₀.trans hs).le
      rw [Function.comp_apply,neg_pressure hp hs',trim,max_eq_right (hs'.trans hp₀.le),
        max_eq_left (le_of_lt hs),sub_eq_add_neg]
    have h' : ε n < z t := by rwa [abs_of_pos hu] at h
    apply HasDerivAt.deriv
    apply ((outside hp hd hz).sub_const ((ε n)^p)).congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h')] with s hs
    have hs' : 0 ≤ z s := (hp₀.trans hs).le
    rw [Function.comp_apply,pos_pressure hp hs',trim,max_eq_left (le_of_lt hs),
      max_eq_right ((neg_nonpos.mpr hs').trans hp₀.le)]
  have hz : (trim p n ∘ z) t = 0 := trim_zero n p (le_of_not_gt h)
  have hz' : trim p n 0 = 0 := trim_zero n p (by rw [abs_zero]; exact hp₀.le)
  rcases lt_trichotomy (z t) 0 with hu|hu|hu
  · apply IsLocalMax.deriv_eq_zero
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hu)] with s hs
    exact (trim_mono hp n (le_of_lt hs)).trans_eq (hz'.trans hz.symm)
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    have hh : |z t| < ε n := by rw [hu,abs_zero]; exact hp₀
    filter_upwards [hd.continuousAt.abs.eventually (gt_mem_nhds hh)] with s hs
    exact trim_zero n p (le_of_lt hs)
  apply IsLocalMin.deriv_eq_zero
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hu)] with s hs
  exact hz.trans_le (hz'.symm.trans_le (trim_mono hp n (le_of_lt hs)))

theorem trim_ac (hp : 0 < p) (hz : AbsolutelyContinuousOnInterval z a b) (n : ℕ) :
    AbsolutelyContinuousOnInterval (trim p n ∘ z) a b := by
  obtain ⟨B,hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hz.continuousOn
  obtain ⟨C,hC,hL⟩ := trim_local hp n B
  have h : LipschitzOnWith (⟨C,hC⟩ : ℝ≥0) (trim p n) {x | |x| ≤ B} :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq,Real.dist_eq]
      exact hL _ _ hx hy
  exact h.comp_absolutelyContinuousOnInterval
    (fun x hx => (Real.norm_eq_abs (z x)).symm.trans_le (hB x hx)) hz

theorem inverse_integral (hp : 0 < p) (hz : AbsolutelyContinuousOnInterval z a b)
    (hd : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt z (w t) t)
    (hi : IntervalIntegrable (fun t => rate p (z t) (w t)) volume a b) :
    (∫ t in a..b, rate p (z t) (w t)) = pressure p (z b)-pressure p (z a) := by
  let F := fun n => deriv (trim p n ∘ z)
  have hl : Tendsto (fun n => ∫ t in a..b, F n t) atTop
      (𝓝 (∫ t in a..b, rate p (z t) (w t))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t => ‖rate p (z t) (w t)‖) _ _ hi.norm
    · filter_upwards [hd] with t ht ht'
      have h := ht (uIoc_subset_uIcc ht')
      by_cases he : z t = 0
      · apply tendsto_const_nhds.congr'
        exact Eventually.of_forall fun n => by
          simp [F,trim_rate hp h,he,rate,not_lt_of_ge (ε_pos n).le]
      apply tendsto_const_nhds.congr'
      filter_upwards [ε_lim.eventually (gt_mem_nhds (abs_pos.mpr he))] with n hn
      rw [show F n t = _ from trim_rate hp h n,ite_eq_left hn]
    · exact Eventually.of_forall fun n =>
        (intervalIntegrable_iff.mp (trim_ac hp hz n).intervalIntegrable_deriv).aestronglyMeasurable
    · refine Eventually.of_forall fun n => ?_
      filter_upwards [hd] with t ht ht'
      rw [show F n t = _ from trim_rate hp (ht (uIoc_subset_uIcc ht')) n]
      split_ifs <;> simp
  apply tendsto_nhds_unique hl
  apply ((trim_lim hp (z b)).sub (trim_lim hp (z a))).congr'
  exact Eventually.of_forall fun n => (trim_ac hp hz n).integral_deriv_eq_sub.symm

theorem inverse_ac (hp : 0 < p) (hz : AbsolutelyContinuousOnInterval z a b)
    (hd : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt z (w t) t)
    (hi : IntervalIntegrable (fun t => rate p (z t) (w t)) volume a b) :
    AbsolutelyContinuousOnInterval (fun t => pressure p (z t)) a b ∧
      ∀ t ∈ uIcc a b, pressure p (z t) = pressure p (z a) +
        ∫ r in a..t, rate p (z r) (w r) := by
  have he (t : ℝ) (ht : t ∈ uIcc a b) : pressure p (z t) = pressure p (z a) +
      ∫ r in a..t, rate p (z r) (w r) := by
    have hsub := uIcc_subset_uIcc left_mem_uIcc ht
    have h₁ := inverse_integral hp (hz.mono hsub)
      (hd.mono fun _ h h' => h (hsub h')) (hi.mono_set hsub)
    linarith only [h₁]
  have hc : AbsolutelyContinuousOnInterval (fun _ => pressure p (z a)) a b :=
    (show ContDiff ℝ 1 (fun _ : ℝ => pressure p (z a)) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  exact ⟨(hc.add (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
    fun t ht => (he t ht).symm,he⟩

#print axioms inverse_ac

end NonLocalLib.Application.E6Continue
