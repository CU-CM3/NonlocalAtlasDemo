module

public import NonLocalLib.Application.F5ScalePenalty
public import NonLocalLib.Application.F5ScaleCenterVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the shrink factor before the initial scale
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol

variable {L B : ℝ}


def dominates (n : ℕ) (s α L δ ρ : ℝ) :=
  2*boundC n s α L δ < unitBall n/4 * (4:ℝ)^power n s * ρ^(-1-s)

structure Tuning (n : ℕ) (s α L δ ρ : ℝ) : Prop where
  sep : Separation n s δ
  threshold : 0 < δ
  small : δ ≤ 1
  large : 2 ≤ L
  pos : 0 < ρ
  max : ρ ≤ 1/32
  gap : dominates n s α L δ ρ

theorem tune [NeZero n] (hs : 0 < s) (hs' : s < 1) (hL : 2 ≤ L) (α : ℝ) :
    ∃ δ ρ, Tuning n s α L δ ρ := by
  obtain ⟨δ,hδ,hδ',sep⟩ := separation (n:=n) hs hs'
  have hk := unitBall_pos n
  have hf : Tendsto (fun t : ℝ => unitBall n/4 * (4:ℝ)^power n s * t^(-1-s))
      (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : -1-s < 0)).const_mul_atTop (by positivity)
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1/32 := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/32))] with t ht h'
    exact ⟨ht,h'⟩
  obtain ⟨ρ,⟨hρ,hρ'⟩,hh⟩ := (h.and (hf.eventually
    (eventually_gt_atTop (2*boundC n s α L δ)))).exists
  exact ⟨δ,ρ,sep,hδ,hδ',hL,hρ,hρ'.le,hh⟩

theorem exceeds (P : Tuning n s α L δ ρ) (hu : ‖e‖=1)
    (hx : |⟪e,x⟫-c| ≤ d) (hr : 0 < r) (hd : 0 < d) (hd' : d ≤ ρ*r) :
    2*(boundC n s α L δ*d*r^(-1-s)) <
      (vol).real (centerBand x e r c d ρ) * (4*ρ*r)^power n s := by
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (center_volume hu hx hr hd P.pos hd')
    (Real.rpow_nonneg (by have := P.pos; positivity) (power n s)))
  rw [gain_size hr P.pos]
  have ht := P.gap
  unfold dominates at ht
  linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ht hd)
    (show 0 < r^(-1-s) by positivity)]

variable [NeZero n]

theorem mass_at_bottom (P : Tuning n s α L δ ρ)
    (hs : 0 < s) (hs' : s < 1) (ha : α < s) (ho : MeasurableSet Ω)
    (he : MeasurableSet E) (hm : Minimal s Ω E) (hc : Clean E)
    (hΩ : ball x r ⊆ Ω) (h : Below E x e r c d) (hu : ‖e‖=1)
    (hr : 0 < r) (hd : 0 < d) (hd' : d ≤ ρ*r)
    (past : History Ω E x α L r d)
    (hy : y ∈ edge E) (hy' : dist y x < ρ*r)
    (hl : ⟪e,y⟫ < c-d+ρ^2*d) :
    (vol).real (centerBand x e r c d ρ ∩ E) * (4*ρ*r)^power n s ≤
      boundC n s α L δ * d * r^(-1-s) := by
  obtain ⟨q,hq,hx,h₁,h₂⟩ := slide h hr hd P.pos P.max hy hy' hl
  have hx' : dist q x ≤ r/8 := by linarith [mul_le_mul_of_nonneg_right P.max hr.le]
  obtain ⟨u,ht⟩ := touching hc hu hr hd (bend_bound hr hd' P.max) hq hx' h₂
  exact one_phase hs hs' ha P.sep P.threshold P.small P.large ho he hm hc hΩ h hu
    hr hd P.pos P.max hd' past ht hx h₁

end NonLocalLib.Application.F5.FlatScale
