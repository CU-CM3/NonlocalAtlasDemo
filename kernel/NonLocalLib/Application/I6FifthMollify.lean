module

public import NonLocalLib.Application.I6FifthSmoothLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform C¹ approximation on the horizontal base by mollification
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
open scoped Convolution ContDiff
open ContinuousLinearMap InnerProductSpace

theorem modulus (T : Board d h C N ι σ)
    {Z : Type*} [NormedAddCommGroup Z] {g : Plane d → Z}
    (hg : Continuous g) {ε : ℝ} (he : 0 < ε) :
    ∃ r > (0:ℝ), ∀ x ∈ body T, ∀ y ∈ ball x r, dist (g y) (g x) ≤ ε := by
  obtain ⟨s,hs⟩ := (compact_body T).isBounded.subset_ball (0 : Plane d)
  have hu := (isCompact_closedBall (0:Plane d) (s+1)).uniformContinuousOn_of_continuous
    hg.continuousOn
  obtain ⟨r,hr,hu'⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  refine ⟨min r 1,lt_min hr zero_lt_one,fun x hx y hy => ?_⟩
  have h₀ : dist x 0 < s := hs hx
  have h₁ : dist y x < min r 1 := hy
  have h₂ : y ∈ closedBall (0:Plane d) (s+1) :=
    (dist_triangle y x 0).trans (by linarith [(lt_min_iff.mp h₁).2])
  exact (hu' y h₂ x (show x ∈ closedBall (0:Plane d) (s+1) from h₀.le.trans (le_add_of_nonneg_right
    zero_le_one)) (lt_min_iff.mp h₁).1).le

theorem smooth_field (T : Board d h C N ι σ) (f : First d) {ε : ℝ} (he : 0 < ε) :
    ∃ q : Field d, ∀ x ∈ body T,
      dist (q.u x) (f.u x) ≤ ε ∧ dist (q.grad x) (f.grad x) ≤ ε := by
  obtain ⟨g,hg,hs,hf⟩ := localize T f
  obtain ⟨r,hr,h₁⟩ := modulus T hg.continuous he
  obtain ⟨s,hs',h₂⟩ := modulus T (hg.continuous_fderiv one_ne_zero) he
  have h : 0 < min r s := lt_min hr hs'
  let b : ContDiffBump (0 : Plane d) := ⟨min r s / 2,min r s,half_pos h,half_lt_self h⟩
  let z := (b.normed volume ⋆[lsmul ℝ ℝ, volume] g)
  have hz : ContDiff ℝ (1+1) z :=
    b.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) b.contDiff_normed
      hg.continuous.locallyIntegrable
  refine ⟨fullField hz, fun x hx => ⟨?_,?_⟩⟩
  · rw [← (hf x hx).eq_of_nhds]
    exact ContDiffBump.dist_normed_convolution_le (φ := b) (μ := volume)
      hg.continuous.aestronglyMeasurable (fun y hy =>
        h₁ x hx y (ball_subset_ball (min_le_left r s) hy))
  rw [grad_dist hz,← (hf x hx).fderiv_eq]
  have hd := hs.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ)
    (b.continuous_normed (μ := volume)).locallyIntegrable hg x
  have hm := ContDiffBump.dist_normed_convolution_le (φ := b) (μ := volume)
    (hg.continuous_fderiv one_ne_zero).aestronglyMeasurable (x₀ := x)
    (fun y hy => h₂ x hx y (ball_subset_ball (min_le_right r s) hy))
  unfold z
  rw [hd.fderiv]
  exact hm

#print axioms smooth_field

end NonLocalLib.Application.I6.Graded.Fifth
