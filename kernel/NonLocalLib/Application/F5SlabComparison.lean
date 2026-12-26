module

public import NonLocalLib.Application.F5SlabValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, comparison of averages in overlapping balls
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

theorem radial_wide (hr : 0 < r) (hy : y ∈ closedBall x (2*r/3)) :
    (1/2:ℝ) ≤ radial x r y := by
  have h : rarg x r y ≤ 1/2 := by
    rw [rarg,inv_mul_le_iff₀ (by positivity)]
    have hh : ‖y-x‖ ≤ 2*r/3 := by simpa [dist_eq_norm] using hy
    linarith [pow_le_pow_left₀ (norm_nonneg _) hh 2,sq_pos_of_pos hr]
  rw [radial,Function.comp_apply,roof,Real.smoothTransition.one_of_one_le (by linarith),mul_one]
  linarith

theorem radial_compare (hr : 0 < r) (hs : 0 < s)
    (hd : dist y x + s ≤ 2*r/3) (z : X) :
    radial y s z ≤ 2*radial x r z := by
  by_cases hz : z ∈ closedBall y s
  · have h : z ∈ closedBall x (2*r/3) :=
      mem_closedBall.mpr (by linarith [dist_triangle z y x,mem_closedBall.mp hz])
    linarith [radial_wide hr h,radial_le y z s]
  rw [radial_out hs hz]
  exact mul_nonneg zero_le_two (radial_nn _ _ _)

theorem Approx.cover_weight (m : Approx b Ω E) (he : MeasurableSet E)
    (hg : ContDiff ℝ 1 g) (hr : 0 < r) (hs : 0 < s)
    (hd : dist y x + s ≤ 2*r/3)
    (hn : ∀ z ∈ closedBall x r, z ∈ frontier E → 0 ≤ g z) :
    m.area (marked g (radial y s)) ≤ 2 * m.area (marked g (radial x r)) := by
  rw [← m.area_scale (mark_r hg x hr)]
  refine m.mono_edge he (isCompact_closedBall x r) (mark_r hg y hs)
    ((mark_r hg x hr).scale 2) ?_ ?_
  · intro z hz
    have ht : z ∉ closedBall y s := fun h => hz
      (mem_closedBall.mpr (by linarith [mem_closedBall.mp h,dist_triangle z y x]))
    simp [marked,radial_out hr hz,radial_out hs ht]
  intro z hz h
  change g z * radial y s z ≤ 2*(g z * radial x r z)
  linarith [mul_le_mul_of_nonneg_left (radial_compare hr hs hd z) (hn z hz h)]

theorem Approx.compare_means (m : Approx b Ω E) (he : MeasurableSet E)
    (hg : ContDiff ℝ 1 g) (hr : 0 < r) (hs : 0 < s)
    (hd : dist y x + s ≤ 2*r/3)
    (hn : ∀ z ∈ closedBall x r, z ∈ frontier E → 0 ≤ g z) :
    m.mean g y s ≤ (2*r^n/s^n)*m.mean g x r := by
  have hl := m.cover_weight he hg hr hs hd hn
  have hc : 0 ≤ m.area (marked g (radial x r)) :=
    m.nonneg_edge he (isCompact_closedBall x r) (mark_r hg x hr)
      (fun z hz => by rw [marked,radial_out hr hz,mul_zero])
      (fun z hz h => mul_nonneg (hn z hz h) (radial_nn _ _ _))
  have h : s ≤ r := by linarith [show 0 ≤ dist y x from dist_nonneg]
  unfold mean
  field_simp
  linarith [mul_le_mul_of_nonneg_left hl hs.le,mul_le_mul_of_nonneg_right h hc]

#print axioms Approx.compare_means

end NonLocalLib.Application.F5.ClassicalArea
