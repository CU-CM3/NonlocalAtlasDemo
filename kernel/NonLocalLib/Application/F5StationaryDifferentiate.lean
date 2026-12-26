module

public import NonLocalLib.Application.F5StationaryRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# F5, differentiating localized perimeter by uniform difference quotients
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

theorem mvt_ball (f g : ℝ → ℝ) (h : ∀ u ∈ ball r δ, HasDerivAt f (g u) u)
    (hs : s ∈ ball r δ) (ht : t ∈ ball r δ) (hst : s < t) :
    ∃ u ∈ ball r δ, g u = (f t - f s)/(t-s) := by
  have hsub : Icc s t ⊆ ball r δ := (convex_ball r δ).ordConnected.out hs ht
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f g hst
    (fun u hu => (h u (hsub hu)).continuousAt.continuousWithinAt)
    (fun u hu => h u (hsub (Ioo_subset_Icc_self hu)))
  exact ⟨u,hsub (Ioo_subset_Icc_self hu),he⟩

theorem uniform_quotient (x : X) (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] r, ∀ y : X,
    |(t-r)⁻¹*(radial x t y - radial x r y) - radialRate x r y| ≤ ε := by
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff_ball.mp
    ((show ∀ᶠ t in 𝓝 r, 0 < t from lt_mem_nhds hr).and (uniform_rate x hr hε))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds r hδ)] with t ht ht'
  intro y
  have hd {s t : ℝ} := mvt_ball (s := s) (t := t) (fun u => radial x u y) (fun u => radialRate x u y)
    (r := r) (δ := δ) (fun u hu => radius_deriv x y (hs u hu).1)
  have hh : ∃ u ∈ ball r δ, radialRate x u y = (radial x t y - radial x r y)/(t-r) := by
    rcases lt_or_gt_of_ne (show t ≠ r from ht) with h|h
    · obtain ⟨u,hu,he⟩ := hd ht' (mem_ball_self hδ) h
      exact ⟨u,hu,he.trans (by rw [← neg_sub _ _,← neg_sub t r,neg_div_neg_eq])⟩
    exact hd (mem_ball_self hδ) ht' h
  obtain ⟨u,hu,he⟩ := hh
  rw [inv_mul_eq_div,← he]
  exact ((hs _ hu).2 y).le

theorem Approx.differentiate (m : Approx b Ω E) (x : X) (hr : 0 < r) :
    HasDerivAt (fun t => m.area (radial x t)) (r⁻¹*m.area (spread x r)) r := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(m.total+1)
  have h := m.bound.nonneg
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ*m.total < ε := by
    have hh : δ*(m.total+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [uniform_quotient x hr hd,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with t ht hp
  have hf := radial_weight x hp
  have hg := radial_weight x hr
  have hh := spread_weight x hr
  have hs := m.area_small (((hf.sub hg).scale (t-r)⁻¹).sub (hh.scale r⁻¹)) (C := δ) ht
  rw [m.area_sub ((hf.sub hg).scale _) (hh.scale r⁻¹),m.area_scale (hf.sub hg),
    m.area_sub hf hg,m.area_scale hh] at hs
  rw [Real.dist_eq,slope_def_field]
  simpa only [div_eq_inv_mul] using hs.trans_lt he

#print axioms Approx.differentiate

end NonLocalLib.Application.F5.ClassicalArea
